import Ternary.HyacinthRatioExact

/-! Round above the dimension divided by the desired scale. -/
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
theorem ceiling {u : Nat} (p : 0<u) (w : u^2≤n) :
    ∃ R : Nat, 0<R ∧ n≤R^2 ∧ u*R≤n+u := by
  let R := n/u+1
  have d := Nat.div_add_mod n u
  have e := Nat.mod_lt n p
  have f : u*R=u*(n/u)+u := Nat.mul_succ _ _
  have i : u≤R := by
    have z : u≤n/u := (Nat.le_div_iff_mul_le p).mpr (by simpa [Nat.pow_two] using w)
    unfold R
    omega
  refine ⟨R,by omega,?_,by omega⟩
  rw [Nat.pow_two]
  exact Nat.le_trans (by omega : n≤u*R) (Nat.mul_le_mul_right _ i)

end Ternary.HyacinthRatio
