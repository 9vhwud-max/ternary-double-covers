import Ternary.SorrelPhaseCharacters

/-! Exact correlation of pair tags. -/
namespace Ternary.SorrelPhase
open Cycle Lift
set_option maxHeartbeats 13830000
set_option maxRecDepth 13836

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
open SorrelPairs (word label Slot)
open SorrelDoubleton (alphabet)
open SorrelGradient (phase row sign2 sign3)
def dot (I : List α) (w : Code ι α) (e q : ι×ι) :=
  tot (words alphabet I.length) (fun v => atom I w e v*atom I w q v)

theorem inner (I : List α) (w : Code ι α) (e q : ι×ι) :
    dot I w e q=if word I w e=word I w q then 4^I.length else 0 := by
  unfold dot atom
  rw [SorrelSeries.mass]
  by_cases h : word I w e=word I w q
  · rw [ite_eq_left h,← SorrelProduct.eqConst]
    apply SorrelProduct.same
    intro i hi
    rw [SorrelGradient.orth,ite_eq_left (SorrelPairs.take h i hi)]
  rw [ite_eq_right h]
  have p : ∃ i∈I, label (w e.1 i) (w e.2 i)≠label (w q.1 i) (w q.2 i) := by
    apply Classical.byContradiction
    intro k
    apply h
    apply List.map_congr_left
    intro i hi
    exact Classical.byContradiction fun c => k ⟨i,hi,c⟩
  obtain ⟨i,hi,t⟩ := p
  apply SorrelProduct.vanish hi
  rw [SorrelGradient.orth,ite_eq_right t]

end Ternary.SorrelPhase
