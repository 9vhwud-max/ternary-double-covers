import Ternary.QuetzalThird

/-! Two adjacent heavy points per forbidden five-set without double spending. -/
namespace Ternary.Quetzal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α : Type} {T : α → α → Bool} {L : List (Tile α)}
variable {a b c d e i j k l : α} {u v w : Tile α}

noncomputable def witness (T : α → α → Bool) (a b c d e : α) (s : Bool) : Tile α :=
  trial a b c d e s (bitB (T b d) (T b e)) (bitC (T d c) (T c e))
    (bitD (T b d) (T d c)) (bitE (T b e) (T c e))

def Five (a b c d e i : α) := i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e

theorem Data.port (h : Data L T) (g : Bow T a b c d e) (s : Bool) :
    Gate T a b c d e s (witness T a b c d e s) := h.test g _ _ _ _ _

theorem Data.paired (h : Data L T) (g : Bow T a b c d e) :
    let x := witness T a b c d e
    (∀ s, 4 ≤ (sectionAt L (x s)).length) ∧
    (∀ s i, x s i ≠ none ↔ Five a b c d e i) ∧
    x false a ≠ x true a ∧ (∀ i, i ≠ a → x false i = x true i) := by
  refine ⟨fun s => (h.port g s).heavy h g, fun s i => Port.support (h.port g s) i, ?_, ?_⟩
  · rw [Port.pa (h.port g false),Port.pa (h.port g true)]
    decide
  · exact fun _ u => trial_other a b c d e _ _ _ _ _ _ u

/-- Pairs charged to different five-subsets are disjoint. -/
theorem Data.disjoint (h : Data L T) (g : Bow T a b c d e)
    {a' b' c' d' e' : α} (j : Bow T a' b' c' d' e')
    (diff : Five a b c d e ≠ Five a' b' c' d' e') (s t : Bool) :
    witness T a b c d e s ≠ witness T a' b' c' d' e' t := by
  intro eq
  apply diff
  funext i
  apply propext
  rw [← (h.paired g).2.1 s i,← (h.paired j).2.1 t i,eq]

theorem twin (f : Local L) :
    ∃ T, Data L T ∧ (∀ U, Data L U → U = T) ∧
      (∀ a b c, Tri T a b c → fan T a b c ∈ L) ∧
      ∀ a b c d e, Bow T a b c d e →
        ∃ x : Bool → Tile α, (∀ s, 4 ≤ (sectionAt L (x s)).length) ∧
          (∀ s i, x s i ≠ none ↔ Five a b c d e i) ∧
          x false a ≠ x true a ∧ (∀ i, i ≠ a → x false i = x true i) := by
  obtain ⟨T,h⟩ := f.obtain_data
  exact ⟨T,h,fun _ u => u.unique h, fun _ _ _ g => h.corner g,
    fun a b c d e g => ⟨witness T a b c d e,h.paired g⟩⟩

end Ternary.Quetzal
