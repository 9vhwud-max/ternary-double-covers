import Ternary.FreesiaSameRead

/-! Every chosen box accepts the same target window. -/
namespace Ternary.FreesiaChoose
open Cycle Lift
set_option maxHeartbeats 17350000
set_option maxRecDepth 17356

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPaint FreesiaRecord FreesiaRank FreesiaCube
variable {L : List (Box d)} {c : Window d} {A : List (List (Fin d))}
open FreesiaBinary
open FreesiaSame
theorem accepts (h : Good L c A) (u : Uniform L A.flatten c A.flatten)
    {t : List (Fin d)} (ht : t ∈ paths A) (p : Conflict L c t)
    (i : Fin d) (hi : i ∈ A.flatten) :
    omission (axis (Classical.choose p) i) ≠ target L c A i := by
  obtain ⟨mem,miss⟩ := Classical.choose_spec p
  apply other_safe
  by_cases m : i ∈ t
  · exact Or.inl ((miss.labels mem u (paths_axes ht) hi).mpr m)
  exact Or.inr ((actual p i).trans (consistent h hi ht m))

end Ternary.FreesiaChoose
