import Ternary.PeafowlFork

/-! Extreme vertices and acyclic intervals. -/
namespace Ternary.Peafowl
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {α : Type} {S : Tile α → Prop} {T : α → α → Bool}
variable {a b c d e i j k l : α} {u v w : Tile α}

theorem Rows.apart (R : Rows S T) (h : T i j = true) : i ≠ j := by
  rintro rfl
  simp [R.diag] at h

theorem Rows.flip (R : Rows S T) (ne : i ≠ j) (h : T i j = false) :
    T j i = true := by rw [R.skew (Ne.symm ne), h]; rfl

theorem Rows.switch (R : Rows S T) (h : T i j = true) :
    T j i = false := by rw [R.skew (Ne.symm (R.apart h)), h]; rfl

def Clear (T : α → α → Bool) (L : List α) : Prop :=
  ∀ a b c, a ∈ L → b ∈ L → c ∈ L → Tri T a b c → False

theorem Clear.trans {L : List α} (g : Clear T L) (R : Rows S T)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (ne : a ≠ c) (t : Bool)
    (x : T a b = t) (y : T b c = t) : T a c = t := by
  cases t with
  | true =>
    cases e : T a c with
    | true => rfl
    | false => exact False.elim (g a b c ha hb hc ⟨x,y,R.flip ne e⟩)
  | false =>
    by_cases ab : a = b
    · exact ab.symm ▸ y
    by_cases bc : b = c
    · exact bc ▸ x
    cases e : T a c with
    | false => rfl
    | true => exact False.elim (g a c b ha hc hb ⟨e, R.flip bc y, R.flip ab x⟩)

/-- Both extreme vertices exist in a finite tournament with no triangle. -/
theorem Clear.extreme {L : List α} (g : Clear T L) (R : Rows S T)
    (h : L ≠ []) (t : Bool) :
    ∃ a ∈ L, ∀ b ∈ L, a ≠ b → T a b = t := by
  induction L with
  | nil => exact False.elim (h rfl)
  | cons a L ih =>
    by_cases e : L = []
    · subst L
      exact ⟨a, by simp, by simp⟩
    have gg : Clear T L := fun _ _ _ p q r =>
      g _ _ _ (List.mem_cons_of_mem _ p) (List.mem_cons_of_mem _ q)
        (List.mem_cons_of_mem _ r)
    obtain ⟨b,hb,f⟩ := ih gg e
    by_cases x : T a b = t
    · refine ⟨a, by simp, ?_⟩
      intro c hc ac
      by_cases y : b = c
      · exact y ▸ x
      exact g.trans R (by simp) (List.mem_cons_of_mem _ hb) hc ac t x
        (f c ((List.mem_cons.mp hc).resolve_left (Ne.symm ac)) y)
    · refine ⟨b, List.mem_cons_of_mem _ hb, ?_⟩
      intro c hc bc
      rcases List.mem_cons.mp hc with v|u
      · subst a
        rw [R.skew bc]
        cases t <;> cases z : T c b <;> simp_all
      · exact f c u bc

/-- Vertices between the endpoints of a reversed edge. -/
def Belt (T : α → α → Bool) (a b i : α) : Prop :=
  T b i = true ∧ T i a = true

theorem belt_clear (R : Rows S T) (ab : T a b = true)
    {L : List α} (g : ∀ i ∈ L, Belt T a b i) : Clear T L := by
  intro i j k hi hj hk h
  have f : Tri T i a b := ⟨(g i hi).2, ab, (g i hi).1⟩
  exact R.no_bow (show Bow T i j k a b from
    ⟨h, f, R.apart (g j hj).2, Ne.symm (R.apart (g j hj).1),
      R.apart (g k hk).2, Ne.symm (R.apart (g k hk).1)⟩)

end Ternary.Peafowl
