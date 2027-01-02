import Ternary.LantanaRepresentativesUnit

/-! Count exactly two signature entries per tail row. -/
namespace Ternary.LantanaBudget
open Cycle Lift
set_option maxHeartbeats 19710000
set_option maxRecDepth 19716

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t g s c : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLayer KolkwitziaBridge KolkwitziaSubset KolkwitziaSelect
open LantanaPrune
open LantanaRepresentatives

theorem entries {A : List (List α)} (w : Rows 2 A) (l : A.length=k) :
    A.flatten.length=2*k := by rw [w.size,l]

end Ternary.LantanaBudget
