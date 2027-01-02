import Ternary.LantanaFamilySquare

/-! A successful last step pays for the entire square. -/
namespace Ternary.LantanaFamily
open Cycle Lift
set_option maxHeartbeats 19800000
set_option maxRecDepth 19806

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

theorem end_budget (X : List α) {P : List α → Prop} {I : List γ}
    {f : γ → InkAt α β} {W : List (List α) → Nat}
    (a : Allow 1 s P I f W) (m : s<I.length) :
    amount X 1 P^2 ≤ payout X 1 W := by
  rw [end_mass,first_pair X 0]
  simp only [sample_empty,total_cons,total_nil,Nat.add_zero]
  exact total_le X _ _ (fun i _ => total_le X _ _ (fun j _ => last_paid a m i j))

end Ternary.LantanaFamily
