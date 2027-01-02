import Ternary.HyacinthSamplingUnfold

/-! Exchange the sum over actual anchors with the mark census. -/
namespace Ternary.HyacinthSampling
open Cycle Lift
set_option maxHeartbeats 18420000
set_option maxRecDepth 18426

open Lower Chart FuchsiaRule
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
open HyacinthRow HyacinthPopulation
open FuchsiaTransfer (CoMarks)
open FuchsiaSelect (flag)
open GentianVolume (volume)
variable {n q m Y Z H R t a l : Nat} {v : Bool} {α : Type}
variable {g : Box n → Box n → Bool} {B C : Box n} {A : List (Box n)} {x : Window n}
open HyacinthVertex
open HyacinthIncident
open HyacinthReceipt
def localTest (g : Box n → Box n → Bool) (A : List (Box n))
    (f : Nat → Nat) (B : Box n) :=
  GentianZone.within B (fun x => f (units (A.filter (g B)) x).length)

theorem swap (g : Box n → Box n → Bool) (A : List (Box n)) (f : Nat → Nat) :
    sample g A f=total A (localTest g A f) := by
  unfold sample site
  simp only [unfold_units,row]
  exact census_total 1 1 A (fun x B => seen true x B*f (units (A.filter (g B)) x).length)

end Ternary.HyacinthSampling
