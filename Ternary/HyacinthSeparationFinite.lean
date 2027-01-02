import Ternary.HyacinthSeparationUnion

/-! An explicit bound retaining the exponential tail and the finite factor. -/
namespace Ternary.HyacinthSeparation
open Cycle Lift
set_option maxHeartbeats 18500000
set_option maxRecDepth 18506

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
theorem finite (g : Double A) (t : Nat) (r : 0<R) (d : n≤R^2) :
    n*(A.length+1)*2^level n*bad A t ≤
    (3*n*(A.length+1)+280*K*(2*t+R)*A.length*2^level n)*(A.length*2^n) := by
  have f : 2^level n*noise A≤3*(A.length*2^n) := FuchsiaCover.exceptional g
  have u := Nat.mul_le_mul_left (n*(A.length+1)*2^level n) (cover A t)
  have j := Nat.mul_le_mul_left (n*(A.length+1)) f
  have k := Nat.mul_le_mul_left (2^level n) (conflict true n (560*K) t A r d).1
  grind

end Ternary.HyacinthSeparation
