import Ternary.WarblerMoment

/-! The bridge directions where an actual partner can move to the root. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- At a common non-root point, the second occurrence can also use the
root letter in exactly these bridge directions. -/
def lifts : {d : Nat} → Point d → Box d → Box d → Nat → Bool
  | 0,_,_,_,_ => false
  | n+1,r,b,c,i =>
    if n = i then decide (li (localBand r.1 b.1) c.1 ≠ 0) else lifts r.2 b.2 c.2 i

def score (w : Nat → Nat) (r : Point d) (b c : Box d) :=
  total (axes r b) fun i => if lifts r b c i then w i else 0

theorem need_bridge (x : Fin 3) (s t : Side) (e : s ≠ .omitOne x) :
    li (localBand x s) t = 0 := by
  cases s <;> cases t <;> rename_i y z <;> revert e <;> revert y z x <;> decide

theorem equal_sum {A : List α} {f g : α → Nat} (e : ∀ i ∈ A, f i = g i) :
    total A f = total A g :=
  Nat.le_antisymm (total_le _ _ _ (fun i hi => Nat.le_of_eq (e i hi)))
    (total_le _ _ _ (fun i hi => Nat.le_of_eq (e i hi).symm))

theorem score_step (w : Nat → Nat) (r : Point (d+1)) (b c : Box (d+1)) :
    score w r b c =
      (if li (localBand r.1 b.1) c.1 = 0 then 0 else w d) + score w r.2 b.2 c.2 := by
  have z : total (axes r.2 b.2) (fun i => if lifts r b c i then w i else 0) =
      score w r.2 b.2 c.2 := by
    apply equal_sum
    intro i hi
    rw [lifts,ite_eq_right (Nat.ne_of_gt (axes_lt hi))]
  unfold score
  rw [axes]
  split
  · rw [total_cons,z,lifts,ite_eq_left rfl]
    simp only [decide_eq_true_eq]
    split <;> first | rfl | (split <;> first | contradiction | rfl)
  · rename_i v
    rw [z,need_bridge _ _ _ v,ite_eq_left rfl,Nat.zero_add]
    rfl

theorem self_score (w : Nat → Nat) (r : Point d) (b : Box d) :
    score w r b b = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [score_step,(self_coeff r.1 b.1).2,ite_eq_left rfl,ih,Nat.zero_add]

end Ternary.Warbler
