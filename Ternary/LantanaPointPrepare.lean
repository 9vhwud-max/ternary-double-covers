import Ternary.LantanaFinalLast

/-! Align the lengths of the shortened schedule and the enlarged index list. -/
namespace Ternary.LantanaPoint
open Cycle Lift
set_option maxHeartbeats 19830000
set_option maxRecDepth 19836

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t g s c : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLayer KolkwitziaBridge KolkwitziaSubset KolkwitziaSelect
open LantanaPrune
open LantanaRepresentatives
open LantanaBudget
open LantanaPack
open LantanaRecord
open LantanaGrid
open LantanaFaces
open LantanaWalk
open LantanaExchange
open LantanaSplit
open LantanaSeat KolkwitziaPaid
open LantanaFamily
open LantanaBound
open LantanaFinal

theorem shorten {C : List β} {u : List Nat} {x : List α} {I : List γ}
    (e : enough C.length (q::u) I.length s) (l : x.length=q) :
    enough C.length u (product I x).length
      (spend C.length (u.length+1) x.length I.length s) := by
  rw [product_size,l]
  exact (LantanaBound.next e).2

end Ternary.LantanaPoint
