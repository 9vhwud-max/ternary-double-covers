import Ternary.FreesiaBinaryWords

/-! Colour each path by one fixed actual witness. -/
namespace Ternary.FreesiaSame
open Cycle Lift
set_option maxHeartbeats 17340000
set_option maxRecDepth 17346

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPaint FreesiaRecord FreesiaRank FreesiaCube
variable {L : List (Box d)} {c : Window d} {A : List (List (Fin d))}
open FreesiaBinary
noncomputable def colour (L : List (Box d)) (c : Window d) : InkAt (Fin d) Bool := by
  classical
  exact fun t i =>
    if h : Conflict L c t then
      tag2 (Face c i) (omission (axis (Classical.choose h) i))
    else false

theorem coloured (L : List (Box d)) (c : Window d) :
    Coloured palette (colour L c) := fun _ _ => in_palette _

theorem actual {t : List (Fin d)} (h : Conflict L c t) (i : Fin d) :
    tag2 (Face c i) (omission (axis (Classical.choose h) i)) = colour L c t i := by
  unfold colour
  rw [dite_eq_left h]

end Ternary.FreesiaSame
