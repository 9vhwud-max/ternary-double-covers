import Ternary.ShearwaterThree

/-! The sharp letter cap meets the even price on the singleton projection. -/
namespace Ternary.Shearwater
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


open MintDual
set_option maxHeartbeats 5600000

def rate (n : Nat) := min (basic n) (16*n)
def limit (n f x : Nat) :=
  if f=3 then min ((x-1)/2) (n-x-2) else min (x/2) (n-x)

def verify (n x y z : Nat) : Bool :=
  if x≤n ∧ y≤n ∧ z≤n ∧ x≠1 ∧ y≠1 ∧ z≠1 ∧ n≤x+y+z ∧ x+y+z+3≤2*n then
    let f := 2*n-(x+y+z)
    let b := min ((n-f)/3) (min (limit n f x) (min (limit n f y) (limit n f z)))
    decide (basic f+(rate x+rate y+rate z)+16*b<32*n ∨
      (f=n ∧ (x=n ∨ y=n ∨ z=n)))
  else true

theorem at_ten : ∀ x y z : Fin 11, verify 10 x.val y.val z.val=true := by decide +kernel
theorem at_eleven : ∀ x y z : Fin 12, verify 11 x.val y.val z.val=true := by decide +kernel
theorem at_twelve : ∀ x y z : Fin 13, verify 12 x.val y.val z.val=true := by decide +kernel

end Ternary.Shearwater
