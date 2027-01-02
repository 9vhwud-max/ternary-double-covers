import Ternary.HyacinthGeometryNoise

/-! A joint finite estimate linear in the permitted shift. -/
namespace Ternary.HyacinthGeometry
open Cycle Lift
set_option maxHeartbeats 18510000
set_option maxRecDepth 18516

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
def tariff (t R : Nat) := K*(560*t+280*R+12)

theorem surface (g : Double A) (t : Nat) (r : 0<R) (d : n≤R^2) :
    n*bad A t≤tariff t R*(A.length*2^n) := by
  have i := linear_noise g
  have u := Nat.mul_le_mul_left n (cover A t)
  have k := (conflict true n (560*K) t A r d).2
  unfold tariff
  grind

end Ternary.HyacinthGeometry
