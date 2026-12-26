import Ternary.PeafowlExtreme

/-! Every pair of overlapping triangles determines a uniform interval. -/
namespace Ternary.Peafowl
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {α : Type} {S : Tile α → Prop} {T : α → α → Bool}
variable {a b c d e i j k l : α} {u v w : Tile α}

theorem belt_bounds (R : Rows S T) (f : Tri T a b c) (g : Tri T a b d)
    (cd : c ≠ d) (ia : i ≠ a) (ib : i ≠ b) (ic : i ≠ c) (id : i ≠ d) :
    (T a i = true → T c i = true) ∧ (T c i = true → T b i = true) := by
  constructor
  · intro t
    cases z : T c i with
    | true => rfl
    | false =>
      have h : Bow T a b d i c := ⟨g, ⟨t, R.flip (Ne.symm ic) z, f.ca⟩,
        Ne.symm ib, f.turn.ne R, Ne.symm id, Ne.symm cd⟩
      exact False.elim (R.no_bow h)
  · intro t
    cases z : T b i with
    | true => rfl
    | false =>
      have h : Bow T b d a c i := ⟨g.turn, ⟨f.bc, t, R.flip (Ne.symm ib) z⟩,
        Ne.symm cd, Ne.symm id, Ne.symm (f.turn.turn.ne R), Ne.symm ia⟩
      exact False.elim (R.no_bow h)

theorem belt_uniform (R : Rows S T) (f : Tri T a b c) (g : Tri T a b d)
    (cd : c ≠ d) (ia : i ≠ a) (ib : i ≠ b) (n : ¬Belt T a b i) :
    T a i = T c i ∧ T b i = T c i := by
  have ic : i ≠ c := by rintro rfl; exact n ⟨f.bc,f.ca⟩
  have id : i ≠ d := by rintro rfl; exact n ⟨g.bc,g.ca⟩
  obtain ⟨x,y⟩ := belt_bounds R f g cd ia ib ic id
  cases p : T a i with
  | true => rw [x p,y (x p)]; exact ⟨rfl,rfl⟩
  | false =>
    have z : T b i = false := by
      cases t : T b i with
      | false => rfl
      | true => exact False.elim (n ⟨t, R.flip (Ne.symm ia) p⟩)
    have u : T c i = false := by
      cases t : T c i with
      | false => rfl
      | true => exact False.elim (by rw [y t] at z; contradiction)
    rw [z, u]; exact ⟨rfl,rfl⟩

def Upper (T : α → α → Bool) (a b c i : α) : Prop :=
  T i a = true ∧ T i b = true ∧ T i c = true

theorem Upper.turn (h : Upper T a b c i) : Upper T b c a i :=
  ⟨h.2.1,h.2.2,h.1⟩

theorem Upper.edge (h : Upper T a b c i) (f : Tri T a b c) (R : Rows S T)
    (ha : T j a = false) : T i j = true := by
  by_cases ja : j = a
  · exact ja.symm ▸ h.1
  by_cases jb : j = b
  · exact jb.symm ▸ h.2.1
  by_cases jc : j = c
  · exact jc.symm ▸ h.2.2
  cases z : T i j with
  | true => rfl
  | false =>
    have ij : i ≠ j := by
      intro eq
      have p := h.1
      rw [eq, ha] at p; contradiction
    have g : Bow T a b c j i := ⟨f, ⟨R.flip ja ha, R.flip ij z, h.1⟩, Ne.symm jb,
      Ne.symm (R.apart h.2.1), Ne.symm jc, Ne.symm (R.apart h.2.2)⟩
    exact False.elim (R.no_bow g)

theorem Upper.wall (h : Upper T a b c i) (f : Tri T a b c) (R : Rows S T)
    (n : ¬Upper T a b c j) : T i j = true := by
  cases p : T j a
  · exact h.edge f R p
  cases q : T j b
  · exact h.turn.edge f.turn R q
  cases r : T j c
  · exact h.turn.turn.edge f.turn.turn R r
  exact False.elim (n ⟨p,q,r⟩)

end Ternary.Peafowl
