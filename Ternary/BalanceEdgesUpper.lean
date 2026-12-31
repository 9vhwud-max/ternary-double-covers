import Ternary.BalanceParitySingle

/-! Lift selected bits to their common upper vertex. -/
namespace Ternary.BalanceEdges
open Cycle Lift
set_option maxHeartbeats 8200000
set_option maxRecDepth 8206

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open Bronzejay (Twice Balanced)
open Fernjay (erase mirror)
open BalanceWeight (Outside)
open BalanceCost (upper)
open BalanceSupport (Mark Valid Affine marked reserve)
open BalanceParity (tallyD)
theorem above (D x : Bits d) (i : Fin d) :
    upper D x i=if D i then true else x i := by
  cases e : D i <;> simp [upper,shift,erase,e]

theorem high (D x : Bits d) {i : Fin d} (e : D i=true) : upper D x i=true := by
  rw [above,ite_eq_left e]

theorem high_same (D x : Bits d) {i : Fin d} (e : D i=true) (b : Bool) :
    upper D (put x i b)=upper D x := by
  funext j
  by_cases k : j=i
  · rw [k,high _ _ e,high _ _ e]
  rw [above,above,other _ _ k]

theorem doubly (D x : Bits d) : upper D (upper D x)=upper D x := by
  funext i
  rw [above,above]
  cases D i <;> rfl

def coeff (D : Bits d) (f : Bits d → Nat) (y : Bits d) (i : Fin d) :=
  f (put (upper D y) i false)

def term (D : Bits d) (f : Bits d → Nat) (y : Bits d) (i : Fin d) :=
  if D i=true ∧ y i=false then coeff D f y i else 0

end Ternary.BalanceEdges
