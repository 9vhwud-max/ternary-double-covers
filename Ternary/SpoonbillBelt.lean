import Ternary.SpoonbillSource

/-! External uniformity at a shared edge. -/
namespace Ternary.Spoonbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl Razorbill
variable {α : Type} {S : Tile α → Prop} {D : Base α} {T : α → α → Bool} {J K : Mask α}
variable {a b c d e i j k l : α} {u v w : Tile α}

/-- For two triangles sharing an edge, outside rows are constant on the belt. -/
theorem Good.sandwich (q : Good D T J) (f : Round T J a b c) (g : Round T J a b d)
    (cd : c ≠ d) (hi : J i = true)
    (ia : i ≠ a) (ib : i ≠ b) (ic : i ≠ c) (id : i ≠ d) :
    (T a i = true → T c i = true) ∧ (T c i = true → T b i = true) := by
  constructor
  · intro t
    cases z : T c i with
    | true => rfl
    | false =>
      have h : Bow T a b d i c := ⟨g.toTri, ⟨t, flip q.table (Ne.symm ic) z, f.ca⟩,
        Ne.symm ib, apart q.table f.bc, Ne.symm id, Ne.symm cd⟩
      exact False.elim (q.safe f.left f.mid g.right hi f.right h)
  · intro t
    cases z : T b i with
    | true => rfl
    | false =>
      have h : Bow T b d a c i := ⟨g.toTri.turn, ⟨f.bc,t,flip q.table (Ne.symm ib) z⟩,
        Ne.symm cd, Ne.symm id, Ne.symm (apart q.table f.ca), Ne.symm ia⟩
      exact False.elim (q.safe f.mid g.right f.left f.right hi h)

theorem Good.uniform (q : Good D T J) (f : Round T J a b c) (g : Round T J a b d)
    (cd : c ≠ d) (hi : J i = true) (n : ¬Belt T a b i) :
    T c i = T d i := by
  by_cases ia : i = a
  · subst i; rw [f.ca,g.ca]
  by_cases ib : i = b
  · subst i; rw [q.table.turn f.bc,q.table.turn g.bc]
  have ic : i ≠ c := by rintro rfl; exact n ⟨f.bc,f.ca⟩
  have id : i ≠ d := by rintro rfl; exact n ⟨g.bc,g.ca⟩
  obtain ⟨x,y⟩ := q.sandwich f g cd hi ia ib ic id
  obtain ⟨u,v⟩ := q.sandwich g f (Ne.symm cd) hi ia ib id ic
  cases p : T a i with
  | true => rw [x p,u p]
  | false =>
    have m (h : T b i = true) : False := n ⟨h,flip q.table (Ne.symm ia) p⟩
    cases r : T c i
    · cases s : T d i
      · rfl
      · exact False.elim (m (v s))
    · exact False.elim (m (y r))

end Ternary.Spoonbill
