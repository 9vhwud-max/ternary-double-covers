import Ternary.LantanaSeatForce

/-! The square of the one-letter count samples two independent last letters. -/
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

theorem end_mass (X : List α) (P : List α → Prop) :
    amount X 1 P^2 =
    total X (fun i => total X (fun j => test (P [i])*test (P [j]))) := by
  have e : amount X 1 P=total X (fun i => test (P [i])) := by
    simp only [amount,sample_sum,sample_empty,total_cons,total_nil,Nat.add_zero]
  rw [e,Nat.pow_two]
  simp only [total_scale]
  simp only [Nat.mul_comm (test _),total_scale]

end Ternary.LantanaFamily
