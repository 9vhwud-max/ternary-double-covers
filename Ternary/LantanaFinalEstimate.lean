import Ternary.LantanaBoundPowers

/-! A uniform inequality for a family with a given allowance. -/
namespace Ternary.LantanaFinal
open Cycle Lift
set_option maxHeartbeats 19820000
set_option maxRecDepth 19826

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

def Estimate (X : List α) (C : List β) (u : List Nat) :=
  ∀ {γ : Type} (I : List γ) (f : γ → InkAt α β) (P : List α → Prop)
    (W : List (List α) → Nat) (s : Nat),
    (∀ i, Coloured C (f i)) → Allow (u.length+1) s P I f W →
    enough C.length u I.length s →
    X.length^(2*(u.length+1))*amount X (u.length+1) P^power u ≤
    (X.length^(u.length+1))^power u * (factor C.length u I.length * payout X (u.length+1) W)

theorem terminal {c g s : Nat} : enough c [] g s ↔ s<g := Iff.rfl

end Ternary.LantanaFinal
