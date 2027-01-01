import Ternary.FreesiaSameRecord

/-! The off-path colour is independent of the missing path. -/
namespace Ternary.FreesiaSame
open Cycle Lift
set_option maxHeartbeats 17340000
set_option maxRecDepth 17346

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPaint FreesiaRecord FreesiaRank FreesiaCube
variable {L : List (Box d)} {c : Window d} {A : List (List (Fin d))}
open FreesiaBinary
def Good (L : List (Box d)) (c : Window d) (A : List (List (Fin d))) :=
  Aligned (Ready L c) (colour L c) A

noncomputable def target (L : List (Box d)) (c : Window d)
    (A : List (List (Fin d))) (i : Fin d) :=
  other (Face c i) (colour L c (avoid A i) i)

theorem consistent (h : Good L c A) {i : Fin d} (hi : i ∈ A.flatten)
    {t : List (Fin d)} (ht : t ∈ paths A) (mt : i ∉ t) :
    colour L c t i=colour L c (avoid A i) i :=
  h.2 i hi t ht _ (avoids ht mt).1 mt (avoids ht mt).2

end Ternary.FreesiaSame
