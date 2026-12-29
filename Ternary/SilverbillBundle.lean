import Ternary.SilverbillSplits

/-! Cancellation for each vertex before summing over omission colours. -/
namespace Ternary.Silverbill
open Lower Chart
set_option maxHeartbeats 4270000
set_option maxRecDepth 4276

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith Duskywing
variable {A B : List (Box d)}
def bundle (A : List (Box d)) (i : Fin d) (x : Window d) (v : Fin 3) :=
  total A fun b => (total A (byColour i v x b))%2

theorem bundle_odd (L : List (Box d)) (i : Fin d) (x : Window d) (v : Fin 3) :
    bundle L i x v%2 = duos L (Skatebird.cross (colour alwaysOn i x v) x)%2 := by
  have t := Tuftedduck.aggregate L (byColour i v x)
  have f (b : Box d) : byColour i v x b b=0 := by simp [split_at]
  simp only [f,total_const,Nat.zero_mul,Nat.zero_add,compare] at t
  rw [bundle,totalMod,t]

theorem contribution (A : List (Box d)) (i : Fin d) (b : Box d) (x : Window d)
    (v : Fin 3) :
    total A (byColour i v x b)%2=
      (if axis b i=.omitOne v then localBit A b x i else 0) := by
  change total A (fun c => byColour i v x b c)%2=_
  by_cases a : axis b i=.omitOne v
  · simp [byColour,a,localBit,sideSum]
  simp [byColour,a,total_const]

theorem counted (L : List (Box d)) (i : Fin d) (x : Window d) :
    sum3 (bundle L i x) ≤ total L (fun b => localBit L b x i) := by
  unfold sum3 bundle
  rw [←total_plus,←total_plus]
  apply total_le
  intro b _
  simp only [contribution]
  cases a : axis b i with
  | one j => simp
  | omitOne j =>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> simp

end Ternary.Silverbill
