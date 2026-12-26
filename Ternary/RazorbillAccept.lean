import Ternary.RazorbillTranslate

/-! Factoring the local test into a mask equation and a ternary hit. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

def localPass (j z u p : Bool) := (j || !z) && (!j || (u == (z && !p)))

def accept (D : Base α) (T : α → α → Bool) (J z : Mask α) :=
  every D.axes fun i => localPass (J i) (z i) (flow D T z i) (flow D T J i)

def tileAt (D : Base α) (T : α → α → Bool) (J : Mask α) : Tile α :=
  fun i => if J i then none else some (flow D T J i)

theorem local_test (j z u p : Bool) (x : Option Bool) :
    factor x z (Bool.xor z j) u (Bool.xor u p) =
    (localPass j z u p && decide ((if j then none else some p) ≠ x)) := by
  cases x with
  | none => revert j z u p; decide
  | some b => revert j z u p b; decide

variable (D : Base α) (T : α → α → Bool)

theorem convert (J z : Mask α) (x : Tile α) (i : α) :
    row D T x i (z,plusMask z J) =
    (localPass (J i) (z i) (flow D T z i) (flow D T J i) &&
      decide (tileAt D T J i ≠ x i)) := by
  simp only [row,flow_plus]
  exact local_test _ _ _ _ _

theorem test (J z : Mask α) (x : Tile α) :
    every D.axes (fun i => row D T x i (z,plusMask z J)) =
    (decide (Meets (tileAt D T J) x) && accept D T J z) := by
  apply Bool.eq_iff_iff.mpr
  simp only [accept,every_iff,convert,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨fun i => (h i (D.full i)).2, fun i hi => (h i hi).1⟩,
    fun h i hi => ⟨h.2 i hi,h.1 i⟩⟩

theorem local_iff (j z u p : Bool) :
    localPass j z u p = true ↔
      (z = true → j = true) ∧ (j = true → u = (z && !p)) := by
  revert j z u p; decide

theorem accept_iff (J z : Mask α) :
    accept D T J z = true ↔
      (∀ i, z i = true → J i = true) ∧
      ∀ i, J i = true → flow D T z i = (z i && !flow D T J i) := by
  simp only [accept,every_iff,local_iff]
  exact ⟨fun h => ⟨fun i => (h i (D.full i)).1,fun i => (h i (D.full i)).2⟩,
    fun h i _ => ⟨h.1 i,h.2 i⟩⟩

theorem accept_empty (J : Mask α) : accept D T J (empty α) = true := by
  rw [accept_iff]
  constructor
  · simp [empty]
  · intro i _
    rw [flow_zero]; rfl

theorem accept_plus {J z u : Mask α} (fz : accept D T J z = true)
    (fu : accept D T J u = true) : accept D T J (plusMask z u) = true := by
  obtain ⟨a,b⟩ := (accept_iff _ _ _ _).mp fz
  obtain ⟨c,d⟩ := (accept_iff _ _ _ _).mp fu
  rw [accept_iff]
  constructor
  · intro i
    unfold plusMask
    cases p : z i <;> cases q : u i
    · simp
    · exact fun _ => c _ q
    · exact fun _ => a _ p
    · simp
  · intro i hi
    rw [flow_plus,b i hi,d i hi]
    unfold plusMask
    cases flow D T J i <;> simp

end Ternary.Razorbill
