import Ternary.HaloClipVariance
import Ternary.Flip

/-! Every odd total at a star has an odd child, for arbitrary box lists.
Keep the full star transport with an arbitrary layer weight. -/
namespace Ternary.IrisGap
open Lower Chart DawnMix EmberPattern FlarePick GaleTie SupportCode HaloClip
set_option maxHeartbeats 3000000
variable {d : Nat} {A M : List (Box (d+3))}

def bit (A M : List (Box (d+3))) (x : Window d) := qty A M x % 2

theorem oddChild (A M : List (Box (d+3))) (x : Window d)
    (i : Fin d) (hi : axis x i = none) :
    bit A M x ≤ sum3 (fun v => bit A M (child x i v)) := by
  have split (L : List (Box (d+3))) :
      marked L (tailVol x) % 2 =
      (sum3 fun v => marked L (tailVol (child x i v))) % 2 := by
    induction L with
    | nil => rfl
    | cons b L ih =>
      obtain ⟨k,hk⟩ := Active.factor x (tail b) i
      have t := hk none
      rw [←hi,put_back,hi] at t
      simp only [marked,sum3,total_cons,tailVol,child,t,hk,overlap,Nat.add_mul] at ih ⊢
      omega
  have := split A
  have := split M
  simp only [sum3,bit,qty,data] at *
  omega

private theorem countFree (x : Window d) (a : Nat) :
    sumI (fun i => if axis x i = none then a else 0) = stars x*a ∧
    sumI (fun i => if axis x i = none then 0 else a) = (d-stars x)*a := by
  induction d with
  | zero => simp [sumI,stars]
  | succ d ih =>
    have t := stars_le x.2
    rw [sumI,sumI,stars]
    change (if x.1 = none then a else 0) +
      sumI (fun i => if axis x.2 i = none then a else 0) = _ ∧
      (if x.1 = none then 0 else a) +
      sumI (fun i => if axis x.2 i = none then 0 else a) = _
    rw [(ih x.2).1,(ih x.2).2]
    by_cases e : x.1 = none
    · simp only [e,ite_true,Nat.succ_sub_succ,Nat.succ_mul];omega
    · simp only [e,ite_false,Nat.succ_sub t,Nat.succ_mul];omega

theorem flow (A M : List (Box (d+3))) (F : Nat → Nat) :
    census 1 1 (fun x => stars x*(F (stars x)*bit A M x)) ≤
    census 1 1 (fun x => (d-stars x)*(F (stars x+1)*bit A M x)) := by
  have cost (i : Fin d) :
      census 1 1 (fun x => if axis x i = none then F (stars x)*bit A M x else 0) ≤
      census 1 1 (fun x => if axis x i = none then 0 else F (stars x+1)*bit A M x) := by
    have e := transport 1 1 i (fun x => F (stars x+1)*bit A M x)
    simp only [Nat.one_mul] at e
    rw [←e]
    apply census_mono;intro x
    split
    · next hi =>
        simp only [stars_child x i hi,sum3,←Nat.mul_add]
        exact Nat.mul_le_mul_left _ (oddChild A M x i hi)
    · exact Nat.le_refl _
  have z := sumI_mono cost
  rw [←census_sumI,←census_sumI] at z
  simp only [(countFree _ _).1,(countFree _ _).2] at z
  exact z

def err (q : Nat) : Nat := q*q + 64 - 16*q

theorem elementary (q : Nat) : err q + 16*q = q*q+64 ∧
    q%2 ≤ err q ∧ 16 ≤ 2*q + err q + q%2 := by
  unfold err
  by_cases e : q < 9
  · rcases (show q=0∨q=1∨q=2∨q=3∨q=4∨q=5∨q=6∨q=7∨q=8 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ q by omega)
  simp only [Nat.add_mul,Nat.mul_add];omega

def energy (A M : List (Box (d+3))) := census 1 1 (fun x => err (qty A M x))

theorem identity (A M : List (Box (d+3))) {g : Nat} (e : A.length+M.length+g = 8*2^d) :
    energy A M + (A.length+M.length)^2 = overlapMass A M + g*g := by
  have t := congrArg (census 1 1) (funext (fun x => (elementary (qty A M x)).1))
  rw [census_add,census_mul,quantity,census_add,doubleCount,census_const,show 1+3*1=4 by rfl,
      show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at t
  unfold energy
  have := congrArg (fun z => z*z) e
  have := congrArg (fun z => z*(A.length+M.length)) e
  grind

end Ternary.IrisGap
