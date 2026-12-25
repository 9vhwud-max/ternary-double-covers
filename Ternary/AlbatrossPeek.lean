import Ternary.AlbatrossInterval

/-! Extract a required letter from two minimum labels. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
def peek (p q : Ten) (f : Ten → Bool) :=
  let xs := candidates p q
  xs.all fun a => xs.all fun b =>
    !tailOK p q a b || f a || f b || f (rest p q a b)

variable {p q a b c : Ten} {f : Ten → Bool}

theorem Join.shows (h : Join p q a b c) (u : Honest a) (v : Honest b)
    (w : Honest c) (x : price a=46) (y : price b=46) (t : peek p q f=true) :
    f a=true ∨ f b=true ∨ f c=true := by
  have i : a∈candidates p q := List.mem_filter.mpr ⟨u.minimal x,h.le⟩
  have j : b∈candidates p q := List.mem_filter.mpr ⟨v.minimal y,h.turn.le⟩
  have K := List.all_eq_true.mp (List.all_eq_true.mp t a i) b j
  simp only [tailOK,h.pair,h.recover,h.turn.turn.le,w.possible,
    Bool.and_self,Bool.not_true,Bool.false_or,Bool.or_eq_true] at K
  exact or_assoc.mp K

theorem Join.seen (h : Join p q a b c) (u : Honest a) (v : Honest b)
    (w : Honest c) (m : price p+2*price q<154) (r : peek p q f=true) :
    f a=true ∨ f b=true ∨ f c=true := by
  have := h.total
  have := u.at_least; have := v.at_least; have := w.at_least
  by_cases x : price a=46
  · by_cases y : price b=46
    · exact h.shows u v w x y r
    have z := h.turn.turn.shows w u v (by omega) x r
    rcases z with g|g|g
    · exact .inr (.inr g)
    · exact .inl g
    · exact .inr (.inl g)
  have z := h.turn.shows v w u (by omega) (by omega) r
  rcases z with g|g|g
  · exact .inr (.inl g)
  · exact .inr (.inr g)
  · exact .inl g

end Ternary.Albatross
