import Ternary.NightjarStrict
import Ternary.GannetCoherent

/-! Pool the signed faces by their sets of free positions. -/
namespace Ternary.Blossomhead
open Lower Chart
set_option maxHeartbeats 4980000
set_option maxRecDepth 4986

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

/-- Only sets of free directions, not physical axes or occurrences. -/
abbrev Fan (d : Nat) := Fin d → Prop

variable {D : Fan d}

noncomputable def fans (r : Point d) : List (Item d) → List (Fan d)
  | [] => []
  | a::L =>
    let B := fans r L
    if Root.agreement r a.1 = 0 ∨ Free r a.1 ∈ B then B else Free r a.1 :: B

theorem fan_mem : D ∈ fans r L ↔
    ∃ a ∈ L, Root.agreement r a.1 ≠ 0 ∧ Free r a.1 = D := by
  induction L with
  | nil => simp [fans]
  | cons a L ih =>
    rw [fans]
    simp only [List.mem_cons]
    split
    · next h =>
      rw [ih]
      constructor
      · rintro ⟨u,hu,hv,hw⟩; exact ⟨u,Or.inr hu,hv,hw⟩
      rintro ⟨u,hu,hv,hw⟩
      rcases hu with rfl | he
      · rw [← hw] at ih ⊢
        exact ih.mp (h.resolve_left hv)
      exact ⟨u,he,hv,hw⟩
    · next h =>
      rw [List.mem_cons,ih]
      constructor
      · rintro (he|⟨u,hu,hv,hw⟩)
        · exact ⟨a,Or.inl rfl,fun e => h (.inl e),he.symm⟩
        exact ⟨u,Or.inr hu,hv,hw⟩
      rintro ⟨u,hu,hv,hw⟩
      rcases hu with rfl | he
      · exact Or.inl hw.symm
      exact Or.inr ⟨u,he,hv,hw⟩

theorem fan_nodup (r : Point d) (L : List (Item d)) : (fans r L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a L ih =>
    rw [fans]
    dsimp only
    split
    · exact ih
    · next h => exact List.nodup_cons.mpr ⟨fun e => h (.inr e),ih⟩

theorem fan_free (hD : D ∈ fans r L) : ∃ i, D i := by
  obtain ⟨a,_,ha,rfl⟩ := fan_mem.mp hD
  apply Classical.byContradiction
  intro h
  exact ha (clean_iff.mpr fun i hi => h ⟨i,hi⟩)

end Ternary.Blossomhead
