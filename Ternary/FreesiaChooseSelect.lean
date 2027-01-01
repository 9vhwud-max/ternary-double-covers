import Ternary.FreesiaChooseDecode

/-! A single witness function for all transversals. -/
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
def AllPaid (L : List (Box d)) (c : Window d) (A : List (List (Fin d)))
    (g : List (Fin d) → Box d) :=
  ∀ t ∈ paths A, g t ∈ L ∧ Miss c t (g t) ∧
    ∀ i ∈ A.flatten, omission (axis (g t) i)≠target L c A i

theorem select_all (w : Rows 2 A) (h : Good L c A)
    (u : Uniform L A.flatten c A.flatten) : ∃ g, AllPaid L c A g := by
  classical
  obtain ⟨s,hs⟩ := row_alive w (by decide)
  obtain ⟨e,_⟩ := (h.1 s hs).2.1
  let g (t : List (Fin d)) := if p : Conflict L c t then Classical.choose p else e
  refine ⟨g,?_⟩
  intro t ht
  have p := (h.1 t ht).2.1
  unfold g
  rw [dite_eq_left p]
  have m := Classical.choose_spec p
  exact ⟨m.1,m.2,accepts h u ht p⟩

end Ternary.FreesiaChoose
