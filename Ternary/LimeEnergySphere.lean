import Ternary.KiteEnergy

/-! A mask marked at x has a marked binary cube through x.
Count shared incidences on any sphere about x, without discarding outliers. -/
namespace Ternary.LimeEnergy
open Lower Chart Active SupportCode DawnMix Kite
set_option maxHeartbeats 2300000
variable {d : Nat}

def choose : Nat → Nat → Nat
  | 0,r => if r=0 then 1 else 0
  | n+1,0 => choose n 0
  | n+1,r+1 => choose n r + choose n (r+1)

def radius : {d : Nat} → Window d → Window d → Nat
  | 0,_,_ => 0
  | _+1,x,y => (if x.1=y.1 then 0 else 1) + radius x.2 y.2

def hitRing (x y : Window d) (r : Nat) := if radius x y = r then 1 else 0
def shell (x : Window d) (r : Nat) (f : Window d → Nat) :=
  census 1 1 (fun y => hitRing x y r * f y)

private theorem ends (x : Cut) (f : Cut → Nat) (a : f x = 1) (k : Nat)
    (s : sum4 f = 1+k) (r n z : Nat) :
    sum4 (fun y => (if (if x=y then 0 else 1) + n = r then 1 else 0) * (f y*z)) =
      ((if n=r then 1 else 0) + k*(if 1+n=r then 1 else 0))*z := by
  have h (u v : Nat) : sum4 (fun y => (if x=y then u else v)*(f y*z)) = (u+k*v)*z := by
    rcases (show x=none ∨ x=some 0 ∨ x=some 1 ∨ x=some 2 by
      clear a
      cases x with
      | none => simp
      | some t => revert t;decide) with
      rfl|rfl|rfl|rfl <;> simp +decide [sum4,sum3,a] at s ⊢ <;> grind
  rw [←h]
  apply congrArg sum4;funext y;by_cases p : x=y <;> simp [p]

private theorem expand (x : Window (d+1)) (f : Cut → Nat) (w : Window d → Nat)
    (a : f x.1 = 1) (k : Nat) (s : sum4 f = 1+k)
    (h : ∀ r, shell x.2 r w = choose d r * k^r) (r : Nat) :
    shell x r (fun y => f y.1*w y.2) = choose (d+1) r * k^r := by
  have m : shell x r (fun y => f y.1*w y.2) =
      shell x.2 r w + k*census 1 1 (fun y => (if 1+radius x.2 y=r then 1 else 0)*w y) := by
    rw [shell,shell,census,←census_mul,←census_add]
    apply congrArg (census 1 1)
    funext y
    have e := ends x.1 f a k s r (radius x.2 y) (w y)
    rw [Nat.add_mul,Nat.mul_assoc k] at e
    simpa only [hitRing,radius,sum4,sum3,Nat.one_mul] using! e
  rw [m,h]
  cases r with
  | zero => simp [choose,census_const]
  | succ r =>
    have t : (fun y => (if 1+radius x.2 y=r+1 then 1 else 0)*w y) =
        fun y => hitRing x.2 y r * w y := by
      funext y;simp [hitRing,Nat.add_comm 1]
    rw [t,←shell,h,choose,Nat.pow_succ];grind

theorem area (x : Window d) (r : Nat) :
    census 1 1 (fun y => hitRing x y r) = choose d r * 3^r := by
  induction d generalizing r with
  | zero => cases r <;> simp [radius,hitRing,census,choose]
  | succ d ih =>
    simpa only [shell,Nat.one_mul,Nat.mul_one] using
      expand x (fun _ => 1) (fun _ => 1) rfl 3 rfl
        (fun a => by simpa [shell] using ih x.2 a) r

theorem cube (x : Window d) (b : Box d) (p : oddHit x b=1) (r : Nat) :
    shell x r (fun y => oddHit y b) = choose d r := by
  induction d generalizing r with
  | zero => cases r <;> simp [shell,hitRing,radius,census,choose,oddHit,vol]
  | succ d ih =>
    have bit (y : Window (d+1)) :
        oddHit y b = (overlap y.1 b.1%2) * oddHit y.2 b.2 := by
      unfold oddHit
      rw [vol,Nat.mul_mod]
      by_cases a : overlap y.1 b.1%2=0
      · simp [a]
      rw [show overlap y.1 b.1%2=1 by omega];simp
    rw [bit] at p
    have u : overlap x.1 b.1%2=1 ∧ oddHit x.2 b.2=1 := by
      by_cases a : overlap x.1 b.1%2=0
      · simp [a] at p
      have z : overlap x.1 b.1%2=1 := by omega
      rw [z,Nat.one_mul] at p;exact ⟨z,p⟩
    have t : sum4 (fun y => overlap y b.1%2) = 1+1 := by
      cases b.1 with
      | one j | omitOne j => revert j;decide
    rw [funext bit]
    simpa using expand x (fun y => overlap y b.1%2) (fun z => oddHit z b.2) u.1 1 t
      (fun j => by simpa using ih x.2 b.2 u.2 j) r

theorem radial (M : List (Box d)) (x : Window d) (r : Nat) :
    choose d r*count M x ≤ shell x r (count M) := by
  unfold count shell
  simp only [←total_scale]
  rw [census_total 1 1 M (fun y b => hitRing x y r*oddHit y b)]
  apply total_le;intro b _
  by_cases a : oddHit x b=1
  · rw [a,Nat.mul_one];exact Nat.le_of_eq (cube x b a r).symm
  rw [show oddHit x b=0 by unfold oddHit at *;omega,Nat.mul_zero]
  exact Nat.zero_le _

theorem height (M : List (Box d)) (x : Window d) (r : Nat) :
    choose d r*count M x ≤ choose d r*3^r + risk M := by
  have e (y) : hitRing x y r * count M y ≤ hitRing x y r + shared M y*count M y := by
    unfold hitRing shared;split <;> split <;> simp <;> omega
  have z := census_mono 1 1 e
  rw [census_add,area,←book] at z
  exact Nat.le_trans (radial M x r) z

end Ternary.LimeEnergy
