import Ternary.ShearwaterBoundary
import Ternary.TiliaFrontier

/-! Exact small prices and a separate cost when some column is not a panel. -/
namespace Ternary.Woodcock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


open MintDual

/-- Price per sixteen units; the entry at length one is unused. -/
def peak (n : Nat) := if n=8 then 120 else if n≤9 then basic n
  else if n=13 then 212 else 16*n

/-- Upper price if the list has at least one non-panel coordinate. -/
def lowerPeak (n : Nat) :=
  match n with
  | 3 => 24
  | 4 => 40
  | 5 => 56
  | 6 => 74
  | 7 => 92
  | 8 => 114
  | 9 => 132
  | _ => 0

def span (n x : Nat) := min (x/2) (n-x)

def audit (n x y z : Nat) : Bool :=
  if x≤n ∧ y≤n ∧ z≤n ∧ x≠1 ∧ y≠1 ∧ z≠1 ∧ n≤x+y+z ∧ x+y+z+2≤2*n then
    let f := 2*n-(x+y+z)
    let b := min ((n-f)/3) (min (span n x) (min (span n y) (span n z)))
    decide (basic f+(basic x+basic y+basic z)+16*b≤2*lowerPeak n ∨
      (f=n ∧ (x=n ∨ y=n ∨ z=n)))
  else true

set_option maxHeartbeats 4800000

theorem ok2 : ∀ x y z : Fin 3, audit 2 x.val y.val z.val=true := by decide +kernel
theorem ok3 : ∀ x y z : Fin 4, audit 3 x.val y.val z.val=true := by decide +kernel
theorem ok4 : ∀ x y z : Fin 5, audit 4 x.val y.val z.val=true := by decide +kernel
theorem ok5 : ∀ x y z : Fin 6, audit 5 x.val y.val z.val=true := by decide +kernel
theorem ok6 : ∀ x y z : Fin 7, audit 6 x.val y.val z.val=true := by decide +kernel
theorem ok7 : ∀ x y z : Fin 8, audit 7 x.val y.val z.val=true := by decide +kernel
theorem ok8 : ∀ x y z : Fin 9, audit 8 x.val y.val z.val=true := by decide +kernel
theorem ok9 : ∀ x y z : Fin 10, audit 9 x.val y.val z.val=true := by decide +kernel

end Ternary.Woodcock
