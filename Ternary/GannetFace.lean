import Ternary.GannetRoute

/-! Signs of tensor coefficients on an exceptional face. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}

/-- The free coordinates of the signed support of an occurrence. -/
def Free (r : Point d) (b : Box d) (i : Fin d) := axis b i = .one (axis r i)

theorem clean_iff : Root.agreement r b=0 ↔ ∀ i, ¬Free r b i := by
  induction d with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ => rfl⟩
  | succ n ih =>
    rw [Root.agreement]
    by_cases e : b.1=.one r.1
    · have h : Free r b 0 := e
      rw [ite_eq_left e]
      exact ⟨fun p => False.elim (by omega),fun h' => False.elim (h' 0 h)⟩
    rw [ite_eq_right e,ih]
    constructor
    · intro h i
      cases i using Fin.cases with
      | zero => exact e
      | succ i => exact h i
    · exact fun h i => h i.succ

theorem clean_raw (h : Root.agreement r b=0) (m : Word Bool d) :
    0 ≤ raw r b m := by
  induction d with
  | zero => change (0:Int) ≤ 1; decide
  | succ n ih =>
    have e : b.1 ≠ .one r.1 := clean_iff.mp h 0
    rw [Root.agreement,ite_eq_right e] at h
    rw [raw_cons]
    exact Int.mul_nonneg (signs _ _ e _).1 (ih h _)

theorem clean_bid (h : Root.agreement r a.1=0) (m : Word Bool d) :
    0 ≤ bid r m a :=
  Int.mul_nonneg (Int.le_of_lt (price_ge _)) (clean_raw h m)

theorem negative_match (h : bid r m a < 0) : ∃ i, Free r a.1 i := by
  apply Classical.byContradiction
  intro e
  have hz : Root.agreement r a.1=0 :=
    clean_iff.mpr (fun i hi => e ⟨i,hi⟩)
  have := clean_bid hz m
  omega

theorem pass (h : ∀ i, Free r b i → axis m i=true) :
    0 ≤ (-1 : Int)^Root.agreement r b * raw r b m := by
  induction d with
  | zero => change (0:Int) ≤ (-1)^0 * 1; decide
  | succ n ih =>
    have hp := ih (r:=r.2) (b:=b.2) (m:=m.2) (fun i hi => h i.succ hi)
    rw [Root.agreement,raw_cons]
    by_cases e : b.1=.one r.1
    · have he := structure_cell r.1 b.1
      rw [ite_eq_left e] at he
      have hm : m.1=true := h 0 e
      rw [ite_eq_left e,Int.pow_succ,hm,he.2]
      grind
    rw [ite_eq_right e]
    have := Int.mul_nonneg (signs _ _ e m.1).1 hp
    grind

end Ternary.Gannet
