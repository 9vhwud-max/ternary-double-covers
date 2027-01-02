import Ternary.OrchidSilenceCount

/-! A silent test kills at least half the selections. -/
namespace Ternary.OrchidSilence
open Cycle Lift
set_option maxHeartbeats 21680000
set_option maxRecDepth 21686

open Lower Chart
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineRail NerineTwo NerineWide OleariaFace OleariaShare OleariaScope
variable {α : Type} {X Y Z U V W : List α} {x y z : α}
variable {p q s t : α → Bool} {P : List (α → Bool)}
variable {C : List (Col α)} {c A B : Col α} {d k n : Nat}
variable {i j a b e f : Fin 3}
theorem layer_bound (a : p∈P) (h : (Y.filter p).length=0) :
    2^P.length≤2*layer 0 1 Y P := by
  apply Nat.le_trans (count a)
  apply Nat.mul_le_mul_left
  apply OleariaFace.compare
  intro S _
  unfold marked
  split
  · rename_i b
    have g : keep Y S=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y v
      obtain ⟨u,r⟩ := NerineEvent.mem.mp v
      have w := List.length_pos_of_mem (show y∈Y.filter p from List.mem_filter.mpr ⟨u,r p b⟩)
      omega
    simp [OleariaOut.site,bill,g]
  exact Nat.zero_le _

end Ternary.OrchidSilence
