import Ternary.FreesiaPaidSeparate

/-! Preserve their marks at one stamped window. -/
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
theorem collected (u : Uniform L A.flatten c A.flatten)
    {g : List (Fin d) → Box d} (f : AllPaid L c A g) :
    (paths A).map g ⊆ units L (stamp A.flatten c (toRow (target L c A))) := by
  intro b hb
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
  obtain ⟨mem,miss,safe⟩ := f t ht
  exact miss.paid mem u (paths_axes ht) safe

theorem simultaneous (w : Rows 2 A) (nd : A.flatten.Nodup)
    (u : Uniform L A.flatten c A.flatten) (h : Good L c A) :
    2^A.length ≤ countAt L (stamp A.flatten c (toRow (target L c A))) := by
  obtain ⟨g,f⟩ := select_all w h u
  have a := (separate w nd u f).length_le_of_subset (collected u f)
  rw [List.length_map,w.vol] at a
  exact a

end Ternary.FreesiaPaid
