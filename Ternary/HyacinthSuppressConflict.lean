import Ternary.HyacinthUnionLaw

/-! Charge a simultaneous two-ended test with no multiplicity restriction. -/
namespace Ternary.HyacinthSuppress
open Cycle Lift
set_option maxHeartbeats 18480000
set_option maxRecDepth 18486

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
theorem conflict (v : Bool) (a l t : Nat) (A : List (Box n)) (r : 0<R) (d : n≤R^2) :
    2*a*(A.length+1)*volume (Event (link v a l t) A)≤
      A.length*(l*(2*t+R)*(A.length*2^n)) ∧
    2*a*volume (Event (link v a l t) A)≤l*(2*t+R)*(A.length*2^n) :=
  arbitrary (law _ _ _ _ _) (fun B _ => fenced _ _ _ _ A B) r d

end Ternary.HyacinthSuppress
