import Ternary.TreetopValues

/-! The local physical overlap and the exceptional equal pair. -/
namespace Ternary.Whimbrel
open Lower Chart
set_option maxHeartbeats 3920000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
def Can (b c : Box d) : Prop := ∃ x, Mark b c x

def Touch (s t : Side) : Prop := On s t none ∨ ∃ i, On s t (some i)

instance (s t : Side) : Decidable (Touch s t) :=
  inferInstanceAs (Decidable (On s t none ∨ ∃ i, On s t (some i)))

theorem touch {s t : Side} {u : Cut} (j : On s t u) : Touch s t := by
  cases u with
  | none => exact .inl j
  | some i => exact .inr ⟨i,j⟩

theorem mark_rev (h : Mark b c x) : Mark c b x := by
  rw [Mark,litSwap];exact h

theorem mode_rev (s t : Side) : mode s t=mode t s := by
  cases s with
  | one i => cases t <;> rfl
  | omitOne i =>
    cases t with
    | one j => rfl
    | omitOne j => revert i j;decide +kernel

theorem plan_rev (b c : Box d) : plan b c=plan c b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    rw [plan,plan,mode_rev,ih b c]

theorem same {s t : Side} {i : Fin 3} (m : On s t (some i)) (n : ¬On s t none) :
    s=t := by
  revert m n
  cases s with
  | one j | omitOne j =>
    cases t with
    | one k | omitOne k => revert j k i;decide +kernel

theorem diff {s t : Side} {i : Fin 3} (m : mode s t=some i) : s≠t := by
  rintro rfl
  cases s <;> simp [mode] at m

end Ternary.Whimbrel
