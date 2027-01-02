import Ternary.HyacinthGeometrySurface

/-! The shift and dimension can be traded at the actual root. -/
namespace Ternary.HyacinthRatio
open Cycle Lift
set_option maxHeartbeats 18520000
set_option maxRecDepth 18526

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
theorem exact_ratio (g : Double A) (r : 0<R) (d : n≤R^2)
    (w : h*tariff t R≤n) : h*bad A t≤A.length*2^n := by
  by_cases p : 0<n
  · have i := Nat.mul_le_mul_left h (surface g t r d)
    have f := Nat.mul_le_mul_right (A.length*2^n) w
    apply Nat.le_of_mul_le_mul_left _ p
    grind
  have y : 0<tariff t R := Nat.mul_pos (by decide) (by omega)
  have b := Nat.le_mul_of_pos_right h y
  rw [show h=0 by omega,Nat.zero_mul]
  exact Nat.zero_le _

end Ternary.HyacinthRatio
