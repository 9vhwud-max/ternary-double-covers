import Ternary.WaxwingRecover

/-! A mixed-column table requiring a different hue and letter. -/
namespace Ternary.Wheatear
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Woodcock

open MintDual

/-- The weakest child with index different from the charged hue
supplies either a non-panel gap or a geometric rebate. -/
def Cases (m k c : Nat) : Prop :=
  c≤415 ∨ (m=4 ∧ k=2 ∧ c≤419) ∨ (m=5 ∧ k=2 ∧ c≤416) ∨
    (m=6 ∧ k=3 ∧ c≤424) ∨ (m=7 ∧ k=3 ∧ c≤420)

instance decCases (m k c : Nat) : Decidable (Cases m k c) := by
  unfold Cases;infer_instance

def matrix (x y z : Nat) : Bool :=
  if x≤13 ∧ y≤13 ∧ z≤13 ∧ x≠1 ∧ y≠1 ∧ z≠1 ∧ 13<x+y+z ∧ x+y+z+3≤26 then
    let f := 26-(x+y+z)
    let k := min (Shearwater.limit 13 f x)
      (min (Shearwater.limit 13 f y) (Shearwater.limit 13 f z))
    decide (Cases (min x (min y z)) k (basic f+(peak x+peak y+peak z)+16*k))
  else true

set_option maxHeartbeats 5800000

theorem rows : ∀ x y z : Fin 14, matrix x.val y.val z.val=true := by decide +kernel

theorem decrease {m k b t : Nat} (v : Cases m k (t+16*k)) (w : b≤k) :
    Cases m b (t+16*b) := by
  unfold Cases at *
  omega

end Ternary.Wheatear
