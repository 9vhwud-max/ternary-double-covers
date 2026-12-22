import Ternary.HaloClipPrice
import Ternary.BeaconInventory

/-! Ordered pairs sharing an odd window control the entire squared deficit. -/
namespace Ternary.HaloClip
open Lower Chart DawnMix EmberPattern FlarePick GaleTie SupportCode
set_option maxHeartbeats 3500000
variable {d : Nat} {A M : List (Box (d+3))}

def overlapMass (A M : List (Box (d+3))) :=
  let L := (A++M).map tail
  total L (fun b => total L (Beacon.jointSize b))

theorem doubleCount (A M : List (Box (d+3))) :
    census 1 1 (fun x => qty A M x * qty A M x) = overlapMass A M := by
  let L := (A++M).map tail
  have e (x : Window d) : qty A M x = total L (oddHit x) := by
    simp [qty,data,marked,L,total,Function.comp_def,oddHit,tailVol]
  have z (x : Window d) : qty A M x * qty A M x =
      total L (fun b => oddHit x b * total L (oddHit x)) := by
    rw [e]
    simp only [Nat.mul_comm (oddHit x _) (total L _),total_scale]
  rw [funext z,census_total 1 1 L (fun x b => oddHit x b * total L (oddHit x))]
  apply congrArg (total L)
  funext b
  simp only [←total_scale]
  exact census_total 1 1 L (fun x c => oddHit x b * oddHit x c)

private theorem squareVar (q s t n g d : Nat) :
    2*t*(n+g*d)*q+8*g*(n+g*d)*s ≤
    t*t*(q*q)+8*g*t*(s*q)+16*g*g*(s*s)+(n+g*d)*(n+g*d) := by
  have sq (a b : Nat) : 2*a*b ≤ a*a+b*b := by
    rcases Nat.le_total a b with h|h
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h;grind
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h;grind
  have := sq (t*q+4*g*s) (n+g*d)
  grind

private theorem varCore (d n t g s v w z : Nat) (p : 0<t) (e : n+g=8*t)
    (a : 2*t*(n+g*d)*(t*n)+8*g*(n+g*d)*s ≤
        t*t*z+8*g*t*w+16*g*g*v+(n+g*d)*((n+g*d)*(t*t)))
    (b : 12*d*(t*t)+2*w ≤ 2*d*t*n)
    (u : 4*s=d*(t*t)) (r : 16*v=d*(d+3)*(t*t)) :
    n*n+3*d*g*g ≤ z := by
  have := Nat.mul_le_mul_left (4*g*t) b
  have := congrArg (fun y => 2*g*(n+g*d)*y) u
  have := congrArg (fun y => g*g*y) r
  have := congrArg (fun y => 12*g*d*t*t*y) e
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos p p)
  grind

theorem variance (lo : Floor (d+2)) (h : Mixed A M)
    {g : Nat} (e : A.length+M.length+g=8*2^d) :
    (A.length+M.length)*(A.length+M.length)+3*d*g*g ≤ overlapMass A M := by
  have a := census_mono 1 1 (fun x => squareVar (qty A M x) (stars x) (2^d)
    (A.length+M.length) g d)
  simp only [census_add,census_mul,census_const,quantity,doubleCount,show 1+3*1=4 by rfl] at a
  have b := faceBound lo h
  have u := (moments d).1
  have r := (moments d).2
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at a b u r
  rw [←Nat.mul_assoc g d (2^d*2^d),←Nat.add_mul,←Nat.add_mul] at a
  exact varCore _ _ _ _ _ _ _ _ (Nat.two_pow_pos d) e a b u r

theorem sparse (lo : Floor (d+2)) (h : Mixed A M)
    (p : overlapMass A M < (A.length+M.length)*(A.length+M.length)+3*d) :
    8*2^d ≤ A.length+M.length := by
  apply Nat.le_of_not_gt;intro u
  obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt u)
  have := variance lo h e.symm
  have := Nat.mul_le_mul_left (3*d) (Nat.mul_le_mul (show 1 ≤ g by omega) (show 1 ≤ g by omega))
  grind

theorem relative (lo : Floor (d+2)) (h : Mixed A M) (pos : 0 < d) (z : Nat)
    (p : z*z*overlapMass A M ≤ z*z*((A.length+M.length)*(A.length+M.length))+3*d*4^d) :
    8*z*2^d ≤ z*(A.length+M.length)+2^d := by
  rcases Nat.le_total (A.length+M.length) (8*2^d) with w|w
  · obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le w
    have f := Nat.mul_le_mul_left (z*z) (variance lo h e.symm)
    have r : z*g ≤ 2^d := by
      apply Nat.le_of_not_gt;intro v
      have := Nat.mul_lt_mul_of_pos_left (Nat.mul_self_lt_mul_self v) (show 0 < 3*d by omega)
      rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at p
      grind
    have := congrArg (fun m => z*m) e
    grind
  have := Nat.mul_le_mul_left z w
  grind

end Ternary.HaloClip
