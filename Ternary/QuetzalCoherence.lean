import Ternary.QuetzalRoot

/-! One simultaneous XOR extension from four-coordinate tests. -/
namespace Ternary.Quetzal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α : Type} {T : α → α → Bool} {L : List (Tile α)}
variable {a b c d e i j k l : α} {u v w : Tile α}

theorem Data.cycle (h : Data L T) (g : Tri T a b c) :
    ∃ w ∈ L, Marks w a b c := by
  let P := Four a b c a
  let x : Inside P := ⟨a,.inr rfl⟩
  let y : Inside P := ⟨b,.inl (.inr (.inl rfl))⟩
  let z : Inside P := ⟨c,.inl (.inr (.inr rfl))⟩
  have t : Tri (part T P) x y z := ⟨g.ab,g.bc,g.ca⟩
  obtain ⟨v,hv,s⟩ := (h.rows a b c a).triple t
  obtain ⟨w,hw,p,e⟩ := in_deck.mp hv
  refine ⟨w,hw,?_⟩
  intro i
  constructor
  · intro n
    rcases p i n with u|u
    · exact u
    · exact .inl u
  · rintro (rfl|rfl|rfl)
    · exact (congrFun e x).trans s.dot
    · exact (congrFun e y).trans s.turn.dot
    · exact (congrFun e z).trans s.turn.turn.dot

theorem marks_view (m : Marks w a b c) (d : α) :
    Marks (view (Four a b c d) w) ⟨a,.inl (.inl rfl)⟩
      ⟨b,.inl (.inr (.inl rfl))⟩ ⟨c,.inl (.inr (.inr rfl))⟩ := by
  intro i
  change w i.val = none ↔ _
  rw [m]
  constructor
  · rintro (p|p|p)
    · exact .inl (Subtype.ext p)
    · exact .inr (.inl (Subtype.ext p))
    · exact .inr (.inr (Subtype.ext p))
  · rintro (p|p|p)
    · exact .inl (congrArg Subtype.val p)
    · exact .inr (.inl (congrArg Subtype.val p))
    · exact .inr (.inr (congrArg Subtype.val p))

/-- The same carrier has the forced bit in *every* exterior direction. -/
theorem Data.prescribed (h : Data L T) (g : Tri T a b c) (hw : w ∈ L)
    (m : Marks w a b c) (ia : i ≠ a) (ib : i ≠ b) (ic : i ≠ c) :
    w i = some (vote (T a i) (T b i) (T c i)) := by
  let P := Four a b c i
  let x : Inside P := ⟨a,.inl (.inl rfl)⟩
  let y : Inside P := ⟨b,.inl (.inr (.inl rfl))⟩
  let z : Inside P := ⟨c,.inl (.inr (.inr rfl))⟩
  let j : Inside P := ⟨i,.inr rfl⟩
  have t : Tri (part T P) x y z := ⟨g.ab,g.bc,g.ca⟩
  have v : view P w ∈ deck P L :=
    in_deck.mpr ⟨w,hw,fun l n => .inl ((m l).mp n),rfl⟩
  exact (h.rows a b c i).outside (i := j) v (marks_view m i) t
    (fun e => ia (congrArg Subtype.val e)) (fun e => ib (congrArg Subtype.val e))
    (fun e => ic (congrArg Subtype.val e))

theorem Data.corner (h : Data L T) (g : Tri T a b c) : fan T a b c ∈ L := by
  obtain ⟨w,hw,m⟩ := h.cycle g
  have eq : w = fan T a b c := by
    funext i
    by_cases p : On a b c i
    · exact ((m i).mpr p).trans (((fan_marks T a b c) i).mpr p).symm
    rw [h.prescribed g hw m (fun x => p (.inl x)) (fun x => p (.inr (.inl x)))
      (fun x => p (.inr (.inr x)))]
    simp [fan,p]
  rwa [eq] at hw

end Ternary.Quetzal
