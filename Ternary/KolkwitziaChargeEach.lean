import Ternary.KolkwitziaChargeProject

/-! Every leading position now earns at least one middle pair. -/
namespace Ternary.KolkwitziaCharge
open Cycle Lift
set_option maxHeartbeats 19450000
set_option maxRecDepth 19456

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

theorem each_head {C : List β} {f : InkAt α β} {x y : List α} {R : List α → Prop}
    {z w : α} (v : Coloured C f) (many : C.length^2<y.length)
    (hz : accepts R y z) (hw : accepts R y w)
    (h : traceWord (bundle f x) y z=traceWord (bundle f x) y w) :
    x.length ≤ total x (fun a => hitPair R y (restrictLabel f a) z w) := by
  have e := total_le x (fun _ => 1) (fun a => hitPair R y (restrictLabel f a) z w)
    (fun _ ha => middle (fun _ _ => v _ _) many hz hw (project_table h ha))
  rw [total_const,Nat.one_mul] at e
  exact e

end Ternary.KolkwitziaCharge
