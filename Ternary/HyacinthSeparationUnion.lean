import Ternary.HyacinthLocalChoice

/-! Cover all failures by the old exceptional set and one graph event. -/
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
noncomputable def bad (A : List (Box n)) (t : Nat) := volume (fun x => ¬Separation t A x)

noncomputable def noise (A : List (Box n)) := volume (fun x => ¬Simultaneous A x)

theorem cover (A : List (Box n)) (t : Nat) :
    bad A t≤noise A+volume (Event (link true n (560*K) t) A) := by
  apply GentianVolume.vol_add
  intro x b
  by_cases s : Simultaneous A x
  · exact Or.inr (Classical.byContradiction fun w => b (choice s w))
  · exact Or.inl s

end Ternary.HyacinthSeparation
