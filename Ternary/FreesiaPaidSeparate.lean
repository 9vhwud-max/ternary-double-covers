import Ternary.FreesiaChooseSelect

/-! Distinguish the actual boxes by their base-letter pattern. -/
namespace Ternary.FreesiaPaid
open Cycle Lift
set_option maxHeartbeats 17360000
set_option maxRecDepth 17366

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPaint FreesiaRecord FreesiaRank FreesiaCube
variable {L : List (Box d)} {c : Window d} {A : List (List (Fin d))}
open FreesiaBinary
open FreesiaSame
open FreesiaChoose
theorem separate (w : Rows 2 A) (nd : A.flatten.Nodup)
    (u : Uniform L A.flatten c A.flatten)
    {g : List (Fin d) → Box d} (f : AllPaid L c A g) :
    ((paths A).map g).Nodup := by
  apply distinct _ _ (simple_paths w nd)
  intro t ht s hs eq
  apply determined nd ht hs
  intro i hi
  have hi' := paths_axes ht hi
  apply ((f s hs).2.1.labels (f s hs).1 u (paths_axes hs) hi').mp
  rw [←eq]
  exact ((f t ht).2.1.labels (f t ht).1 u (paths_axes ht) hi').mpr hi

end Ternary.FreesiaPaid
