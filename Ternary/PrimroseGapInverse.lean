import Ternary.PrimroseCoverNoSingle

/-! Expose the shortest parity in a deficient box list. -/
namespace Ternary.PrimroseGap
open Cycle Lift
set_option maxHeartbeats 23430000
set_option maxRecDepth 23436

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimrosePowers
open PrimroseHalf
open PrimroseCube
open PrimroseWeight
open PrimroseBound
open PrimroseCeiling
open PrimroseTight
open PrimroseGuard
open PrimroseCancel
open PrimrosePartial
open PrimroseTotal
open PrimroseBlock
open PrimroseCover
theorem inverse (h : Double (U++V)) (e : Synced U V)
    (v : (U++V).length < 2*2^d) :
    V.length=2^d ∧
    ∃ p R, (p::R).Sublist (readout d) ∧ Fair V R ∧ (∀ x∈V, p x=code R x) ∧
      bill V (p::R)=2*2^d ∧ 2^(R.length+1)*(2*2^d-(U++V).length) ≤ 2^d := by
  rw [List.length_append] at v ⊢
  have a := OleariaScope.actual h e
  have t := center a
  have b := PrimroseBlock.witness a
  unfold columns at b t
  rw [NerineTransfer.table_size] at b t
  exact ⟨(t v).1,b v⟩

end Ternary.PrimroseGap
