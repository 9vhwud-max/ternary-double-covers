import Ternary.HyacinthBalanceDyadic

/-! A single sublinear choice gives vanishing relative exceptions. -/
namespace Ternary.HyacinthBalance
open Cycle Lift
set_option maxHeartbeats 18540000
set_option maxRecDepth 18546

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
open HyacinthSampling
open GentianChannels (span)
open GentianZone (within)
open GentianVariance (singles)
open HyacinthSelective
open HyacinthCharter
open HyacinthPrice
open HyacinthSieve
open GentianMarks (Trigger)
open FuchsiaSpread
open FuchsiaBasis (K)
variable {h : Nat}
open HyacinthUnion
open HyacinthSuppress
open FuchsiaRadius (Rim level)
open FuchsiaEscape (Simultaneous Strong)
open GentianTailwind (Separation)
open HyacinthLocal
open HyacinthSeparation
open HyacinthGeometry
open HyacinthRatio
open HyacinthLimit
theorem diagonal (g : Double A) (d : 2^160*h^2≤n) :
    h*volume (fun x => ¬Separation (2^80*h) A x)≤A.length*2^n := by
  apply dyadic g d
  rw [←Nat.pow_two,Nat.mul_pow,←Nat.pow_mul]
  exact d

end Ternary.HyacinthBalance
