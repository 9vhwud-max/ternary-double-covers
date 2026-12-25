import Ternary.AlbatrossBank

/-! Two minimum letters determine the remaining label. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
def tailOK (p q a b : Ten) :=
  totalOK p q a b && bound p q (rest p q a b) && light (rest p q a b)

def candidates (p q : Ten) := catalog.filter (bound p q)

def test (p q : Ten) :=
  let xs := candidates p q
  xs.any fun a => xs.any (tailOK p q a)

def gate (p q : Ten) :=
  decide (138≤price p+2*price q) &&
  (decide (154≤price p+2*price q) || test p q)

variable {p q a b c : Ten}

theorem Join.firstTwo (h : Join p q a b c) (u : Honest a) (v : Honest b)
    (w : Honest c) (x : price a=46) (y : price b=46) : test p q=true := by
  have t : a∈candidates p q := List.mem_filter.mpr ⟨u.minimal x,h.le⟩
  have r : b∈candidates p q := List.mem_filter.mpr ⟨v.minimal y,h.turn.le⟩
  refine List.any_eq_true.mpr ⟨a,t,List.any_eq_true.mpr ⟨b,r,?_⟩⟩
  simp only [tailOK,h.pair,h.recover,h.turn.turn.le,w.possible,Bool.and_self]

theorem Join.allowed (h : Join p q a b c) (u : Honest a) (v : Honest b)
    (w : Honest c) : gate p q=true := by
  have f := h.total
  have x := u.at_least; have y := v.at_least; have z := w.at_least
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
  apply Bool.or_eq_true_iff.mpr
  by_cases r : 154≤price p+2*price q
  · exact Or.inl (decide_eq_true r)
  right
  by_cases i : price a=46
  · by_cases j : price b=46
    · exact h.firstTwo u v w i j
    exact h.turn.turn.firstTwo w u v (by omega) i
  exact h.turn.firstTwo v w u (by omega) (by omega)

end Ternary.Albatross
