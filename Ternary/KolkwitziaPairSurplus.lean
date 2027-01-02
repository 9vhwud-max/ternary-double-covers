import Ternary.KolkwitziaChargeEach

/-! A single unit beyond the signature threshold forces a complete cube. -/
namespace Ternary.KolkwitziaPair
open Cycle Lift
set_option maxHeartbeats 19460000
set_option maxRecDepth 19466

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLookup KolkwitziaScore KolkwitziaSquare
open KolkwitziaEqual
open KolkwitziaCommon
open KolkwitziaWinner
open KolkwitziaEntry
open KolkwitziaRecord
open KolkwitziaLayer
open KolkwitziaBridge
open KolkwitziaSubset
open KolkwitziaSelect
open KolkwitziaSum
open KolkwitziaBound
open KolkwitziaCharge

theorem earned {C : List β} {f : InkAt α β} {x y : List α} {P R : List α → Prop}
    {z w : α} (v : Coloured C f) (hx : Fixed x P R f) (many : C.length^2<y.length)
    (wide : FreesiaScale.cost y.length*C.length^4<x.length)
    (hz : accepts R y z) (hw : accepts R y w)
    (h : traceWord (bundle f x) y z=traceWord (bundle f x) y w) :
    1 ≤ receipt P f x y z w := by
  have u := Nat.le_trans (each_head v many hz hw h) (pairs_bound v hx y z w)
  apply Nat.pos_of_ne_zero
  intro e
  rw [e,Nat.mul_zero,Nat.add_zero] at u
  omega

end Ternary.KolkwitziaPair
