import Ternary.LantanaSelectorBounded

/-! At every positive depth the constants are controlled by a double exponential degree. -/
namespace Ternary.LantanaSquare
open Cycle Lift
set_option maxHeartbeats 20000000
set_option maxRecDepth 20006

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra
open LantanaDesign
open LantanaRatio
open LantanaCoupon
open LantanaEase
open LantanaChain
open LantanaWhole
open LantanaSignal
open LantanaValues
open LantanaBalance
open LantanaTiming
open LantanaShapes
open LantanaSelector

theorem regular (n : Nat) :
    KolkwitziaBlend.Rule (n+1) (2*ratio 2 n) (LantanaShapes.budget 2 (2*ratio 2 n)) ∧
    2^(2*n+4)*(2*ratio 2 n)≤2^(5*2^n) := by
  have h := bounded (admit_plan (by decide : 2≤2) n)
  rw [plan_length,plan_power] at h
  exact ⟨h,binary_signal n⟩

end Ternary.LantanaSquare
