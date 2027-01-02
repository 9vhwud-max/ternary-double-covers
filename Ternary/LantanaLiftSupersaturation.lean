import Ternary.LantanaLiftSeed

/-! Uniformly count aligned arrays for every schedule that finishes with a surplus. -/
namespace Ternary.LantanaLift
open Cycle Lift
set_option maxHeartbeats 19850000
set_option maxRecDepth 19856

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
open LantanaPoint
open LantanaTransition

theorem supersaturate {u : List Nat} (X : List α) (P : List α → Prop) (f : InkAt α β)
    (C : List β) (hX : 0<X.length) (v : Coloured C f)
    (e : enough C.length u 1 0) :
    X.length^(2*(u.length+1))*amount X (u.length+1) P^(LantanaBound.power u) ≤
    (X.length^(u.length+1))^(LantanaBound.power u) *
      (LantanaBound.factor C.length u 1 * cubes X (u.length+1) P f) :=
  every X C u hX [()] (fun _ => f) P _ 0 (fun _ => v) (seed P f _) e

end Ternary.LantanaLift
