import Ternary.JasmineBoundRows

/-! A simultaneous test for every ordered pair at a site. -/
namespace Ternary.JasmineJoint
open Cycle Lift
set_option maxHeartbeats 19200000
set_option maxRecDepth 19206

open Lower Chart
open JasmineSignal JasmineScale JasminePrice
open GentianLedger (kept_eq)
open GentianVariance (singles)
open HyacinthVertex HyacinthSampling
variable {n r l j D c q H t : Nat} {B C : Box n} {A L : List (Box n)}
variable {g : Box n → Box n → Bool} {x : Window n}
open JasmineQuota
open JasmineCollect
open JasmineDrift JasmineTotal
open JasmineGrowth
open FuchsiaSelect (flag)
open FuchsiaLocal (part)
open GentianVolume (volume)
open HyacinthIncident (Event)
open HyacinthRow
open JasmineProduct
open JasmineBudget
open JasmineNext
open JasmineRaise
open JasmineLift
variable {g' : Box n → Box n → Bool}
open JasmineSurface
open JasmineReach
open JasmineLower
open GentianChannels (span)
variable {v : Bool}
open JasmineLaw
open JasmineBound
open FuchsiaSpread
def Uniform (a : Nat) (A : List (Box n)) (x : Window n) :=
  ∀ B∈A, ∀ C∈A, vol x B=1 → vol x C=1 →
    contrary B C<loss C B+a ∧ loss C B<contrary B C+a

theorem failure {a : Nat} (e : ¬Uniform a A x) :
    Event (selected true a) A x ∨ Event (selected false a) A x := by
  apply Classical.byContradiction
  intro d
  apply e
  intro B b C c p r
  constructor
  · apply Nat.lt_of_not_le
    intro y
    apply d
    refine Or.inl ⟨B,b,C,c,p,r,?_⟩
    simpa only [selected,Bool.not_true,GentianChannels.eq_true,GentianChannels.eq_false,
      decide_eq_true_eq] using y
  · apply Nat.lt_of_not_le
    intro y
    apply d
    refine Or.inr ⟨B,b,C,c,p,r,?_⟩
    simpa only [selected,Bool.not_false,GentianChannels.eq_true,GentianChannels.eq_false,
      decide_eq_true_eq] using y

end Ternary.JasmineJoint
