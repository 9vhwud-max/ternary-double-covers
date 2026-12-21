import Ternary.AuroraRatio
import Ternary.AuroraDenseFinal

namespace Ternary.Aurora
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
set_option maxHeartbeats 4000000

variable {d n : Nat}
open AuroraDense

noncomputable def room (L : List (Box d)) (M : Fin d → Prop) :=
  sumI fun i => if ¬M i ∧ sumI (AuroraDense.left L M i) = 5 then 1 else 0

theorem usedRoom (L : List (Box d)) (w : Five L) :
    5*(atlas L).length ≤ room L (fun _ => False) := by
  let A := atlas L
  have q := (complete w).1
  have u (i) : total A (fun M => M i) ≤
      (if ¬ False ∧ sumI (AuroraDense.left L (fun _ => False) i) = 5 then 1 else 0) := by
    split
    · exact axisMax A q i
    rename_i t
    have z (M : Band d) (e : M ∈ A) : M i = 0 := by
      obtain ⟨j,x,g,rfl⟩ := mem_atlas.mp e
      by_cases k : component L j i = 1
      · have f := agree k (show component L i i = 1 by simp [component,Path.nil])
        have u : AuroraDense.left L (fun _ => False) i = component L i := by
          funext l;simp [AuroraDense.left]
        exact False.elim (t ⟨by simp,by rw [u,←f];exact fiveGold w g⟩)
      have r : component L j i ≤ 1 := by unfold component;split <;> decide
      omega
    have e : A.map (fun M => M i) = A.map (fun _ => (0:Nat)) := List.map_congr_left z
    exact Nat.le_of_eq ((show total A (fun M => M i) = total A (fun _ => 0) by unfold total;rw [e]).trans
      ((total_const A 0).trans (Nat.zero_mul _)))
  have p := sumI_mono u
  rw [sumI_swap] at p
  have k : A.map sumI = A.map (fun _ => (5:Nat)) :=
    List.map_congr_left (fun N m => (q.1 N m).2)
  have e : total A sumI = total A (fun _ => 5) := by unfold total;rw [k]
  rw [e,total_const] at p
  simpa [room,A] using p

theorem shrinking {L : List (Box (n+1))} {M : Fin (n+1) → Prop}
    (f : Fit L M 5 false) {i} (m : M i) (a : Fin 3) :
    room (restrictList L i a) (AuroraDense.tail M i) ≤ room L M := by
  unfold room
  rw [AuroraDense.split _ i]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  apply sumI_mono; intro j
  split
  · rename_i t
    have r := sumI_mono (compare M L i a j)
    rw [←split_left m] at r
    have b := f.cap _ t.1
    exact Nat.le_of_eq (Eq.symm (ite_eq_left ⟨t.1,by omega⟩))
  exact Nat.zero_le _

end Ternary.Aurora
