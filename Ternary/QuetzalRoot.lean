import Ternary.QuetzalDeck

/-! The radius-four cap, unique rays and induced skew law. -/
namespace Ternary.Quetzal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α : Type} {T : α → α → Bool} {L : List (Tile α)}
variable {a b c d e i j k l : α} {u v w : Tile α}

def Four (a b c d i : α) := On a b c i ∨ i = d

/-- Only the ball of radius four is required to be light. -/
structure Local (L : List (Tile α)) : Prop where
  ends : ∀ t, endpt t ∈ L
  even : EvenGrid L
  cap : ∀ a b c d, Light (deck (Four a b c d) L)

structure Data (L : List (Tile α)) (T : α → α → Bool) : Prop extends Local L where
  row : ∀ i, ray T i ∈ L
  diag : ∀ i, T i i = false

theorem Local.frame (h : Local L) (a b c d : α) :
    Frame (fun w => w ∈ deck (Four a b c d) L) := by
  letI : Nonempty (Inside (Four a b c d)) := ⟨⟨d,.inr rfl⟩⟩
  exact (h.cap a b c d).frame (deck_even h.even _) (deck_ends h.ends _)

theorem Local.one (h : Local L) (i : α) :
    ∃ w ∈ L, w i = none ∧ ∀ j, i ≠ j → w j ≠ none := by
  obtain ⟨U,q⟩ := (h.frame i i i i).rows
  let k : Inside (Four i i i i) := ⟨i,.inr rfl⟩
  obtain ⟨w,hw,p,e⟩ := in_deck.mp (q.row k)
  refine ⟨w,hw, (congrFun e k).trans (ray_self U k), ?_⟩
  intro j n z
  rcases p j z with (r|r|r)|r <;> exact n r.symm

theorem Local.obtain_data (h : Local L) : ∃ T, Data L T := by
  let t (i : α) := Classical.choose (h.one i)
  have ht (i : α) := Classical.choose_spec (h.one i)
  let T (i j : α) := (t i j).getD false
  refine ⟨T, h, ?_, ?_⟩
  · intro i
    have he : ray T i = t i := by
      funext j
      by_cases g : i = j
      · subst j
        exact (ray_self T i).trans (ht i).2.1.symm
      · rw [ray_at T g]
        have hn : t i j ≠ none := (ht i).2.2 j g
        unfold T
        cases e : t i j with
        | none => exact False.elim (hn e)
        | some x => rfl
    rw [he]
    exact (ht i).1
  · intro i
    have hz : t i i = none := (ht i).2.1
    simp [T, hz]

theorem Data.rows (h : Data L T) (a b c d : α) :
    Rows (fun w => w ∈ deck (Four a b c d) L) (part T (Four a b c d)) :=
  ⟨h.frame a b c d,deck_row h.row _,fun j => h.diag j.val⟩

theorem Data.skew (h : Data L T) (g : i ≠ j) : T i j = !T j i := by
  let p : Inside (Four i i i j) := ⟨i,.inl (.inl rfl)⟩
  let q : Inside (Four i i i j) := ⟨j,.inr rfl⟩
  exact (h.rows i i i j).skew (i := p) (j := q) (fun e => g (congrArg Subtype.val e))

theorem Data.diff (h : Data L T) (g : T i j = true) : i ≠ j := by
  rintro rfl
  simp [h.diag] at g

theorem Data.unique (h : Data L T) {U : α → α → Bool} (r : Data L U) : T = U := by
  funext i j
  let p : Inside (Four i i i j) := ⟨i,.inl (.inl rfl)⟩
  let q : Inside (Four i i i j) := ⟨j,.inr rfl⟩
  exact congrFun (congrFun ((h.rows i i i j).unique (r.rows i i i j)) p) q

end Ternary.Quetzal
