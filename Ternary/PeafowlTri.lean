import Ternary.PeafowlRay

/-! A directed triangle forces a common eight-corner carrier. -/
namespace Ternary.Peafowl
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {α : Type} {S : Tile α → Prop} {T : α → α → Bool}
variable {a b c d e i j k l : α} {u v w : Tile α}

def On (a b c i : α) : Prop := i = a ∨ i = b ∨ i = c
def Marks (w : Tile α) (a b c : α) : Prop := ∀ i, w i = none ↔ On a b c i

theorem Marks.turn (h : Marks w a b c) : Marks w b c a := by
  intro i
  rw [h i]
  exact ⟨fun x => x.elim (fun y => .inr (.inr y))
    (fun y => y.imp_right Or.inl), fun x => x.elim (fun y => .inr (.inl y))
    (fun y => y.elim (fun z => .inr (.inr z)) Or.inl)⟩

theorem Marks.dot (h : Marks w a b c) : w a = none := (h a).mpr (.inl rfl)

theorem Marks.out (h : Marks w a b c) (ha : i ≠ a) (hb : i ≠ b) (hc : i ≠ c) :
    w i ≠ none := fun e => ((h i).mp e).elim ha (fun r => r.elim hb hc)

theorem Rows.finish (R : Rows S T) (hw : S w) (h : Tri T a b c)
    (st : ∀ i, w i = none → On a b c i) (m : Meets w (plane (On a b c)))
    (ha : w a = none) : Marks w a b c := by
  have hb : w b = none := by
    by_cases he : w b = none
    · exact he
    have g := R.source hw ha false (by
      intro j hj ne
      rcases st j hj with rfl | rfl | rfl
      · exact False.elim (ne rfl)
      · exact False.elim (he hj)
      · exact h.turn.turn.back R)
    have ht := meet_plane (i := c) m (Or.inr (Or.inr rfl))
    exact False.elim (ht (by rw [g, ray_at T (Ne.symm (h.turn.turn.ne R)),
        h.turn.turn.back R]))
  have hc : w c = none := by
    obtain ⟨j,hj,hja,hjb,_⟩ := R.again hw ha hb (h.ne R)
    have g := ((st j hj).resolve_left hja).resolve_left hjb
    exact g ▸ hj
  intro i
  refine ⟨st i, ?_⟩
  rintro (rfl|rfl|rfl) <;> assumption

theorem turn_on : On a b c = On b c a := by
  funext i
  apply propext
  simp only [On, or_left_comm, or_comm]

theorem Rows.triple (R : Rows S T) (h : Tri T a b c) :
    ∃ w, S w ∧ Marks w a b c := by
  obtain ⟨w, hw, hn, hm⟩ := R.cover (On a b c)
  have st : ∀ i, w i = none → On a b c i := by
    intro i hi
    by_cases g : On a b c i
    · exact g
    · exact False.elim (meet_off hm g hi)
  obtain ⟨j, hj, h0⟩ := has_dot R.toFrame (i := a) (Or.inl rfl) hw hn hm
  refine ⟨w, hw, ?_⟩
  rcases hj with rfl | rfl | rfl
  · exact R.finish hw h st hm h0
  · rw [turn_on] at st hm
    exact (R.finish hw h.turn st hm h0).turn.turn
  · rw [turn_on, turn_on] at st hm
    exact (R.finish hw h.turn.turn st hm h0).turn

/-- The off-triangle letter can be read using at most four axes. -/
theorem Rows.block (R : Rows S T) (hw : S w) (s : Marks w a b c)
    (g : i ≠ a) (j : i ≠ b) (k : i ≠ c)
    (hv : S v) (nz : ∀ l, w l ≠ none → v l ≠ none)
    (thin : ∃ l, w l = none ∧ v l ≠ none)
    (ha : v a = none ∨ v a = some (T i a))
    (hb : v b = none ∨ v b = some (T i b))
    (hc : v c = none ∨ v c = some (T i c)) :
    w i ≠ v i := by
  intro eq
  have hi := s.out g j k
  have m : Together w (ray T i) v := by
    intro l
    by_cases e : i = l
    · subst l
      exact Or.inr (Or.inl eq)
    by_cases u : w l = none
    · rw [ray_at T e, u]
      apply Or.inr
      rcases (s l).mp u with rfl | rfl | rfl
      · exact ha.imp Eq.symm Eq.symm
      · exact hb.imp Eq.symm Eq.symm
      · exact hc.imp Eq.symm Eq.symm
    exact binary u (by simp [ray_at T e]) (nz l u)
  have q := R.flat hw (R.row i) hv m
  have ne : w ≠ ray T i := fun h => hi ((congrFun h i).trans (ray_self T _))
  obtain ⟨l,hl,hl'⟩ := thin
  have nv : w ≠ v := fun h => hl' ((congrFun h l).symm.trans hl)
  exact nz i hi ((congrFun (q.left ne nv) i).symm.trans (ray_self T _))

end Ternary.Peafowl
