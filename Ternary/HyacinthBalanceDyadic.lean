import Ternary.HyacinthLimitSquare

/-! Sufficient dyadic scales for simultaneous separation. -/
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
theorem dyadic (g : Double A) (d : 2^160*h^2≤n) (u : 2^80*h*t≤n) :
    h*volume (fun x => ¬Separation t A x)≤A.length*2^n := by
  have z : width h≤2^80*h :=
    Nat.mul_le_mul_right _ (by decide : 841*K≤2^80)
  have i := Nat.pow_le_pow_left z 2
  rw [Nat.mul_pow,←Nat.pow_mul] at i
  exact square g (Nat.le_trans i d) (Nat.le_trans (Nat.mul_le_mul_right _ z) u)

end Ternary.HyacinthBalance
