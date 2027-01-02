import Ternary.PulsatillaBaseLocal

/-! A recursive test for upper occurrences. -/
namespace Ternary.PulsatillaBase
open Cycle Lift
set_option maxHeartbeats 24070000
set_option maxRecDepth 24076

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
open PulsatillaSignal
open PulsatillaTotal
open PulsatillaFold
open PulsatillaScalar
open PulsatillaProduct
open PulsatillaExact
open PulsatillaOdd
open PulsatillaGauge
open PulsatillaSmall
open PulsatillaTwin
open PulsatillaIntro
open PulsatillaMap
open PulsatillaMark
open PulsatillaLift
open PulsatillaFuse
open PulsatillaToken
open PulsatillaChoose
open PulsatillaDirection
open PulsatillaQuery
open PulsatillaCut
open PulsatillaMatch
theorem boundary (e : Colors (d+1)) (b : Box (d+1)) :
    Upper e b ↔ b.1≠.omitOne (e 0) ∧ Upper (cut e) b.2 := by
  have p (d : Nat) (e : Colors d) (b : Box d) :
      Upper e b ↔ ∀ i, Waterjay.coord b i≠.omitOne (e i) := by
    unfold Upper MaskGate.Sub MaskSource.mask Reedjay.special Snowjay.word Snowjay.form
    simp only [decide_eq_true_eq,local_test]
  rw [p,p]
  constructor
  · intro h
    exact ⟨by simpa only [Waterjay.first] using h 0,
      fun i => by simpa only [Waterjay.next,cut] using h i.succ⟩
  rintro ⟨f,g⟩ i
  cases i using Fin.cases with
  | zero => simpa only [Waterjay.first] using f
  | succ i => simpa only [Waterjay.next,cut] using g i

end Ternary.PulsatillaBase
