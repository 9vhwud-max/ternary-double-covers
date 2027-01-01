import Ternary.SorrelDoubletonIntegral

/-! Four rational sign columns and their correlations. -/
namespace Ternary.SorrelGradient
open Cycle Lift
set_option maxHeartbeats 13820000
set_option maxRecDepth 13826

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
theorem slot {P : Slot → Prop} (h : P none) (k : ∀ a, P (some a)) :
    ∀ s, P s := by
  intro s
  cases s with
  | none => exact h
  | some a => exact k a

theorem grid {P : Slot → Slot → Prop} (a : P none none)
    (b : ∀ t, P none (some t)) (c : ∀ s, P (some s) none)
    (d : ∀ s t, P (some s) (some t)) : ∀ s t, P s t :=
  slot (P:=fun s => ∀ t, P s t) (slot a b) (fun s => slot (c s) (d s))

def phase (s t : Slot) : Rat :=
  if s=none ∨ t=none ∨ s=t then 1 else -1

theorem unit : ∀ s t, phase s t=1 ∨ phase s t= -1 := by apply grid <;> decide +kernel

theorem bound (s t : Slot) : Bound (phase s t) 1 := by
  rcases unit s t with h|h
  · rw [h]; exact Bound.nonneg (by decide)
  rw [h]; exact (Bound.nonneg (by decide : (0:Rat)≤1)).neg

theorem squareOne : ∀ s t, phase s t*phase s t=1 := by apply grid <;> decide +kernel

theorem add : ∀ a b t,
    phase (some a) t*phase (some b) t=phase (label a b) t := by
  have p : ∀ a b, phase (some a) none*phase (some b) none=phase (label a b) none := by decide +kernel
  have q : ∀ a b t, phase (some a) (some t)*phase (some b) (some t)=
      phase (label a b) (some t) := by decide +kernel
  exact fun a b => slot (p a b) (q a b)

theorem sym : ∀ s t, phase s t=phase t s := by apply grid <;> decide +kernel

theorem orth : ∀ s t,
    tot alphabet (fun u => phase s u*phase t u) = if s=t then 4 else 0 := by apply grid <;> decide +kernel

end Ternary.SorrelGradient
