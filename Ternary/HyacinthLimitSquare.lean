import Ternary.HyacinthLimitWidth

/-! A square-root rather than fourth-root exceptional law. -/
namespace Ternary.HyacinthLimit
open Cycle Lift
set_option maxHeartbeats 18530000
set_option maxRecDepth 18536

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
theorem square (g : Double A) (d : width h ^ 2≤n) (u : width h*t≤n) :
    h*bad A t≤A.length*2^n := by
  by_cases p : 0<h
  · have i : 0<width h := Nat.mul_pos (by decide) p
    obtain ⟨R,r,f,z⟩ := ceiling i d
    exact exact_ratio g r f (fits p d u z)
  rw [show h=0 by omega,Nat.zero_mul]
  exact Nat.zero_le _

end Ternary.HyacinthLimit
