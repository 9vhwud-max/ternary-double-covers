import Ternary.HyacinthSeparationFinite

/-! Control the exponential residue on the linear dimension scale. -/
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
theorem top (n : Nat) : n≤4*K*2^level n := by
  have e := Nat.div_add_mod n (4*K)
  have i := Nat.mod_lt n (by decide : 0<4*K)
  apply Nat.le_trans _ (Nat.mul_le_mul_left (4*K) (GentianTilt.binary (level n)))
  rw [level,Nat.mul_add,Nat.mul_one]
  omega

theorem linear_noise (g : Double A) : n*noise A≤12*K*(A.length*2^n) := by
  have f : 2^level n*noise A≤3*(A.length*2^n) := FuchsiaCover.exceptional g
  have j := Nat.mul_le_mul_left (4*K) f
  have u := Nat.mul_le_mul_right (noise A) (top n)
  grind

end Ternary.HyacinthGeometry
