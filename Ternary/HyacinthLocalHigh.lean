import Ternary.HyacinthSuppressOrder

/-! A near-half crossing forces strict payment in both directions. -/
namespace Ternary.HyacinthLocal
open Cycle Lift
set_option maxHeartbeats 18490000
set_option maxRecDepth 18496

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
theorem high (p : Strong B C) (e : Rim B C) : n<560*K*contrary B C := by
  have i := e.1
  have u := p.1 e
  rw [show 560*K*contrary B C=4*(140*K*contrary B C) by grind]
  omega

theorem force (p : Strong B C) (e : Rim B C) (k : pairs B≤pairs C) (z : loss C B≤t) :
    link true n (560*K) t B C=true := by
  have i := high p e
  apply (forward k).mpr
  exact (GentianClash.up _ _ _ _ _).mpr
    ⟨Nat.pos_of_ne_zero (fun a => by rw [a,Nat.mul_zero] at i; omega),Nat.le_of_lt i,z⟩

end Ternary.HyacinthLocal
