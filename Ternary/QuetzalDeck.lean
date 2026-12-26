import Ternary.PeafowlLabel

/-! All-pair projections with arbitrary frozen coordinates. -/
namespace Ternary.Quetzal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α : Type} {T : α → α → Bool} {L : List (Tile α)}
variable {a b c d e i j k l : α} {u v w : Tile α}

/-- Restrict the axes to P, holding the other point coordinates at none. -/
abbrev Inside (P : α → Prop) := {i : α // P i}

def Fits (P : α → Prop) (w : Tile α) := ∀ i, w i = none → P i

def view (P : α → Prop) (w : Tile α) : Tile (Inside P) :=
  fun i => w i.val

noncomputable def deck (P : α → Prop) (L : List (Tile α)) : List (Tile (Inside P)) :=
  (L.filter fun w => decide (Fits P w)).map (view P)

noncomputable def extend (P : α → Prop) (x : Tile (Inside P)) : Tile α :=
  fun i => if h : P i then x ⟨i,h⟩ else none

variable {P : α → Prop} {x : Tile (Inside P)}

theorem meets_extend : Meets w (extend P x) ↔ Fits P w ∧ Meets (view P w) x := by
  constructor
  · intro m
    constructor
    · intro i hi
      by_cases p : P i
      · exact p
      · have g := m i; simp [extend,p,hi] at g
    · rintro ⟨i,h⟩
      simpa [view,extend,h] using m i
  · rintro ⟨f,g⟩ i
    by_cases p : P i
    · simpa [view,extend,p] using g ⟨i,p⟩
    · have q : w i ≠ none := fun h => p (f _ h)
      simpa [extend,p] using q

theorem deck_count (L : List (Tile α)) (P : α → Prop) (x : Tile (Inside P)) :
    (sectionAt (deck P L) x).length = (sectionAt L (extend P x)).length := by
  induction L with
  | nil => simp [deck,sectionAt]
  | cons w L ih =>
    by_cases f : Fits P w
    · by_cases g : Meets (view P w) x
      · have p := meets_extend.mpr (show Fits P w ∧ Meets (view P w) x from ⟨f,g⟩)
        simp [deck,sectionAt,f,p,g] at ih ⊢
        exact ih
      · have p : ¬ Meets w (extend P x) := fun q => g (meets_extend.mp q).2
        simp [deck,sectionAt,f,p,g] at ih ⊢
        exact ih
    · have p : ¬ Meets w (extend P x) := fun q => f (meets_extend.mp q).1
      simp [deck,sectionAt,f,p] at ih ⊢
      exact ih

theorem in_deck : x ∈ deck P L ↔ ∃ w ∈ L, Fits P w ∧ view P w = x := by
  simp [deck, and_assoc]

theorem deck_even (h : EvenGrid L) (P : α → Prop) : EvenGrid (deck P L) := by
  intro y
  rw [deck_count]
  exact h _

theorem deck_ends (ends : ∀ t, endpt t ∈ L) (P : α → Prop) (t : Bool) :
    endpt t ∈ deck P L := by
  exact in_deck.mpr ⟨_,ends t,by simp [Fits,endpt],rfl⟩

def part (T : α → α → Bool) (P : α → Prop) (i j : Inside P) := T i.val j.val

theorem view_ray (T : α → α → Bool) (P : α → Prop) (i : Inside P) :
    view P (ray T i.val) = ray (part T P) i := by
  funext j
  by_cases g : i = j
  · subst j; simp [view]
  have n : i.val ≠ j.val := fun h => g (Subtype.ext h)
  simp [view,ray_at T n,ray_at (part T P) g,part]

theorem deck_row (r : ∀ i, ray T i ∈ L) (P : α → Prop) (i : Inside P) :
    ray (part T P) i ∈ deck P L := by
  refine in_deck.mpr ⟨_,r i.val, ?_,view_ray T P i⟩
  intro j hj
  by_cases h : i.val = j
  · exact h ▸ i.property
  · simp [ray_at T h] at hj

end Ternary.Quetzal
