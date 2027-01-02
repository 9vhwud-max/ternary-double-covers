import Ternary.KolkwitziaArrowsValues

/-! Read only off-diagonal entries of the middle table. -/
namespace Ternary.KolkwitziaLookup
open Cycle Lift
set_option maxHeartbeats 19300000
set_option maxRecDepth 19306

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaArrows

def traceWord (f : InkAt α β) (y : List α) (z : α) :=
  (arrows y).map (fun p => f [p.1,z] p.2)

def toll (c t : Nat) := c ^ (2*FreesiaScale.cost t)

theorem legal {f : InkAt α β} {C : List β} (v : Coloured C f) (y : List α) (z : α) :
    traceWord f y z ∈ sample (2*FreesiaScale.cost y.length) C := by
  rw [←KolkwitziaArrows.size]
  exact paint C (arrows y) (fun p => f [p.1,z] p.2) (fun _ => v _ _)

end Ternary.KolkwitziaLookup
