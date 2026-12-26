import Ternary.OwletEach

/-! Light all-pair families with two normalized antipodes. -/
namespace Ternary.Peafowl
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {α : Type}

/-- Omission word. The base point is the all-none word. -/
abbrev Tile (α : Type) := α → Option Bool

def endpt (t : Bool) : Tile α := fun _ => some t

def Meets (u x : Tile α) : Prop := ∀ i, u i ≠ x i

def Same {β : Type} (x y z : β) : Prop := x = y ∨ x = z ∨ y = z

def Together (u v w : Tile α) : Prop := ∀ i, Same (u i) (v i) (w i)

noncomputable def plane (P : α → Prop) : Tile α :=
  fun i => if P i then some false else none

/-- Only one type of odd point needs a mate: the false/none corners. -/
structure Frame (S : Tile α → Prop) : Prop where
  ends : ∀ t, S (endpt t)
  flat : ∀ {u v w}, S u → S v → S w → Together u v w → Same u v w
  cover : ∀ P : α → Prop, ∃ w, S w ∧ w ≠ endpt true ∧ Meets w (plane P)

variable {S : Tile α → Prop} {u v w : Tile α} {i : α}

theorem Same.left (h : Same u v w) (hu : u ≠ v) (hv : u ≠ w) :
    v = w := (h.resolve_left hu).resolve_left hv

theorem meet_plane {P : α → Prop} (h : Meets w (plane P)) (hi : P i) :
    w i ≠ some false := by simpa [plane, hi] using h i

theorem meet_off {P : α → Prop} (h : Meets w (plane P)) (hi : ¬P i) :
    w i ≠ none := by simpa [plane, hi] using h i

theorem ends_differ [Nonempty α] : (endpt false : Tile α) ≠ endpt true := by
  intro h
  have hx := congrFun h (Classical.choice (inferInstance : Nonempty α))
  simp [endpt] at hx

theorem binary {x y z : Option Bool} (a : x ≠ none) (b : y ≠ none) (c : z ≠ none) :
    Same x y z := by
  cases x <;> cases y <;> cases z <;> simp_all [Same]
  rename_i i j k
  cases i <;> cases j <;> cases k <;> decide

theorem Frame.only [Nonempty α] (f : Frame S) (h : S w)
    (g : ∀ i, w i ≠ none) : w = endpt false ∨ w = endpt true := by
  have t : Together (endpt false) (endpt true) w :=
    fun i => binary (by simp [endpt]) (by simp [endpt]) (g i)
  have q := (f.flat (f.ends false) (f.ends true) h t).resolve_left ends_differ
  exact q.imp Eq.symm Eq.symm

theorem has_dot (f : Frame S) {P : α → Prop} (hp : P i)
    (h : S w) (hne : w ≠ endpt true) (m : Meets w (plane P)) :
    ∃ j, P j ∧ w j = none := by
  letI : Nonempty α := ⟨i⟩
  by_cases he : ∃ j, P j ∧ w j = none
  · exact he
  have hb : ∀ j, w j ≠ none := by
    intro j hj
    by_cases h : P j
    · exact he ⟨j, h, hj⟩
    · exact meet_off m h hj
  have heq := (f.only h hb).resolve_right hne
  exact False.elim (meet_plane m hp (congrFun heq i))

/-- An isolated omitted base letter supplies one row in the tournament. -/
noncomputable def ray (T : α → α → Bool) (i : α) : Tile α :=
  fun j => if i = j then none else some (T i j)

variable {T : α → α → Bool} {j : α}

@[simp]
theorem ray_self (T : α → α → Bool) (i : α) : ray T i i = none := by
  simp [ray]

theorem ray_at (T : α → α → Bool) (h : i ≠ j) :
    ray T i j = some (T i j) := ite_eq_right h

structure Rows (S : Tile α → Prop) (T : α → α → Bool) : Prop extends Frame S where
  row : ∀ i, S (ray T i)
  diag : ∀ i, T i i = false

theorem Frame.rows (f : Frame S) : ∃ T, Rows S T := by
  have one (i : α) : ∃ w, S w ∧ w i = none ∧ ∀ j, i ≠ j → w j ≠ none := by
    obtain ⟨w, hw, hn, hm⟩ := f.cover (fun j => i = j)
    obtain ⟨j, hj, h0⟩ := has_dot f (i := i) rfl hw hn hm
    subst j
    exact ⟨w, hw, h0, fun _ h => meet_off hm h⟩
  let t (i : α) := Classical.choose (one i)
  have ht (i : α) := Classical.choose_spec (one i)
  let T (i j : α) := (t i j).getD false
  refine ⟨T, f, ?_, ?_⟩
  · intro i
    have he : ray T i = t i := by
      funext j
      by_cases h : i = j
      · subst j
        exact (ray_self T i).trans (ht i).2.1.symm
      · rw [ray_at T h]
        have hn : t i j ≠ none := (ht i).2.2 j h
        unfold T
        cases g : t i j with
        | none => exact False.elim (hn g)
        | some x => rfl
    rw [he]
    exact (ht i).1
  · intro i
    have hz : t i i = none := (ht i).2.1
    simp [T, hz]

end Ternary.Peafowl
