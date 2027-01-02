import Ternary.LantanaExchangePairs

/-! The signature budget follows an affine recursion. -/
namespace Ternary.LantanaSplit
open Cycle Lift
set_option maxHeartbeats 19780000
set_option maxRecDepth 19786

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

def spend (c k q g s : Nat) := g*c^(2*k)+FreesiaScale.cost q*s

theorem step {I : List γ} {f : γ → InkAt α β} {R P : List α → Prop}
    {W : List (List α) → Nat} {x : List α} {C : List β}
    (v : ∀ i, Coloured C (f i)) (h : ∀ i ∈ I, Fixed x P R (f i))
    (a : Allow (k+1) s P I f W) :
    Allow k (spend C.length k x.length I.length s) R
      (product I x) (descend f) (slide W x) := by
  intro A w l
  have e := positions v h w l
  exact Nat.le_trans e (by
    rw [spend,Nat.add_assoc]
    exact Nat.add_le_add_left (LantanaExchange.pairs a w l x) _)

end Ternary.LantanaSplit
