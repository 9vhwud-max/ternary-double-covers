import Ternary.LantanaOrderFour

/-! A symbolic coefficient certificate avoids evaluating the palette power. -/
namespace Ternary.LantanaRoots
open Cycle Lift
set_option maxHeartbeats 20050000
set_option maxRecDepth 20056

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
open LantanaSquare
open LantanaClose
open LantanaDigits
open LantanaTrigger
open LantanaOrder

def recorded (b a : Nat) := b*2^a

theorem explicit {u : List Nat} (h : enough 2 u 1 0)
    (e : LantanaBound.power u=q ∧ places u=b)
    (hr : u.length+1=r) (ha : q*u.sum=a) :
    KolkwitziaBlend.Rule r q (recorded b a) := by
  have v := LantanaLadder.binary h
  rw [initial_exact,e.1,e.2,hr,ha] at v
  exact v

end Ternary.LantanaRoots
