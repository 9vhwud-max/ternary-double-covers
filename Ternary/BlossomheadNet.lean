import Ternary.BlossomheadFans

/-! Simultaneous sign reversal inside each pool. -/
namespace Ternary.Blossomhead
open Lower Chart
set_option maxHeartbeats 4980000
set_option maxRecDepth 4986

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

variable {D : Fan d}

noncomputable def entry (r : Point d) (m : Word Bool d) (D : Fan d) (a : Item d) : Int :=
  if Root.agreement r a.1 ≠ 0 ∧ Free r a.1 = D then bid r m a else 0

noncomputable def net (L : List (Item d)) (r : Point d) (m : Word Bool d) (D : Fan d) :=
  zsum L (entry r m D)

/-- Activity before cancellation inside a class of coincident faces. -/
def Appears (L : List (Item d)) (r : Point d) (m : Word Bool d) (D : Fan d) :=
  ∃ a ∈ L, entry r m D a ≠ 0

theorem entry_free (h : entry r m D a ≠ 0) :
    Root.agreement r a.1 ≠ 0 ∧ Free r a.1 = D ∧ bid r m a ≠ 0 := by
  unfold entry at h
  split at h
  · next he => exact ⟨he.1,he.2,h⟩
  · exact False.elim (h rfl)

theorem appears_mem (h : Appears L r m D) : D ∈ fans r L := by
  obtain ⟨a,ha,hb⟩ := h
  have t := entry_free hb
  exact fan_mem.mpr ⟨a,ha,t.1,t.2.1⟩

theorem absent (h : ¬ Appears L r m D) : net L r m D = 0 := by
  unfold net
  suffices (∀ a ∈ L, entry r m D a = 0) → zsum L (entry r m D) = 0 by
    exact this fun a ha => Classical.byContradiction fun e => h ⟨a,ha,e⟩
  clear h
  induction L with
  | nil => intro; rfl
  | cons a L ih =>
    intro he
    rw [zsum_cons,he a (by simp),ih (fun u hu => he u (by simp [hu])),Int.zero_add]

theorem net_flip (hi : D i) (L : List (Item d)) (r : Point d) (m : Word Bool d) :
    net L r (other m i) D = -net L r m D := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold net at *
    rw [zsum_cons,zsum_cons,ih]
    unfold entry
    by_cases e : Root.agreement r a.1 ≠ 0 ∧ Free r a.1 = D
    · have hf : Free r a.1 i := by rw [e.2]; exact hi
      rw [ite_eq_left e,ite_eq_left e,flip_free hf]
      omega
    rw [ite_eq_right e,ite_eq_right e]
    omega

end Ternary.Blossomhead
