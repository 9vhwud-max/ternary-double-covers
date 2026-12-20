import Ternary.Obstructions
import Ternary.ActiveCore
import Ternary.ActiveFiveMixed
import Ternary.Repair
import Ternary.PressureFive
import Ternary.Crossing

/-! Simultaneous obstructions. Witnesses below need not be the same window. -/
namespace Ternary.Active
open Chart Refine
variable {d : Nat} {L : List (Box d)}

private def pack : {n : Nat} → (Fin n → Bool) → Word Bool n
  | 0, _ => ()
  | n+1, f => (f 0,pack (n:=n) (fun i => f i.succ))

private theorem unpack (f : Fin d → Bool) (i : Fin d) : axis (pack f) i = f i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih _ j

noncomputable def activeMask (L : List (Box d)) : Word Bool d := by
  classical
  exact pack (fun i => if inactive L i then false else true)

noncomputable def activeCount (L : List (Box d)) := marked (activeMask L)

theorem inactive_iff (L : List (Box d)) (i : Fin d) :
    axis (activeMask L) i = false ↔ inactive L i := by
  unfold activeMask; rw [unpack]; split <;> simp_all

theorem active_floor (h : Double L) (small : L.length < 2^d) :
    8 ≤ activeCount L ∧ (d ≤ 10 → 9 ≤ activeCount L) := by
  have off := fun i => (inactive_iff L i).mp
  constructor
  · apply Classical.byContradiction
    intro short
    have := seven_active_strict h (activeMask L) (by unfold activeCount at short; omega) off
    omega
  intro hd
  have n := (obstructions h small).dimension
  apply Nat.le_of_not_lt
  intro short
  have low := eight_mixed h (activeMask L) (Nat.le_of_lt_succ short) (by omega) off
  have e : 2^d ≤ cascade 248 262 (d-8) := by
    rcases (by omega : d=9 ∨ d=10) with eq|eq <;> rw [eq] <;> decide
  omega

/-- The former necessary conditions now hold together with arbitrary
weighted contact tests. The five-axis conclusions use only an upper
bound on component size; the number of components can be unbounded. -/
structure Feedback (L : List (Box d)) : Prop extends Obstructions L where
  axes : 8 ≤ activeCount L
  low : d ≤ 10 → 9 ≤ activeCount L
  localPrices : ∀ p : Prices L, ∃ c, count L c = 0 ∧ 10*p.mass c^2 < p.contacts c
  weighted : ∀ a : Fin d → Nat, (∀ i, 0 < a i) →
    ∃ c, count L c = 0 ∧ 3*Refine.cost a L c ^ 2 < cross a L c
  seven : (∀ i, sumI (component L i) ≤ 7) →
    ∃ i, 5 ≤ sumI (component L i) ∧ 2 ≤ hubsAt L i
  five : Five L → 10*2^d ≤ 11*L.length
  density : Five L → 4*Lower.census 1 1 (multiple L) < holes L
  core : Five L → ∃ c i, count L c = 0 ∧ serves L i c ∧ crowd L c = 1 ∧
    sumI (rival L i c) = 4 ∧ hub L i ∧
    2 ≤ sumI (fun j => indicator L j * rival L i c j) ∧
    3 ≤ hubsAt L i ∧ sumI (component L i) = 5
  adjacent : Five L → ∃ c i, cluster L c i
  star : Five L → ∃ c i, pure L i c

theorem feedback (h : Double L) (small : L.length < 2^d) : Feedback L := by
  obtain ⟨x,y⟩ := active_floor h small
  refine ⟨obstructions h small,x,y,Prices.crowded h small,fun a => excess a h small,?_,
    ten_eleven h,fun w => singleton_density h w small,fun w => feedback_core h w small,
    fun w => crossing h w small,fun w => exists_pure h w small⟩
  intro w
  apply Classical.byContradiction
  intro no
  exact Nat.not_le_of_lt small (seven_components h w fun i big =>
    Nat.le_of_not_lt fun e => no ⟨i,big,e⟩)

theorem nine_feedback {L : List (Box 9)} (h : Double L) (small : L.length < 512) :
    Feedback L ∧ (∀ i : Fin 9, ∀ R : List (Box 8), Repairs L i R → 6 ≤ R.length) :=
  ⟨feedback h small,fun _ _ r => nine_complex h small r⟩

end Ternary.Active
