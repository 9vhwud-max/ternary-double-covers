import Ternary.LantanaSquareRule

/-! The shortened schedule also admits the same type of bound. -/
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

theorem shorter (n : Nat) :
    KolkwitziaBlend.Rule (n+2) (degreeAt 2 n) (LantanaShapes.budget 2 (degreeAt 2 n)) ∧
    2^(2*(n+1)+4)*degreeAt 2 n≤2^(5*2^(n+1)) := by
  have h := bounded (short_enough (by decide : 2≤2) n)
  rw [short_length,short_power] at h
  exact ⟨h,short_signal n⟩

end Ternary.LantanaSquare
