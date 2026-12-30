import Ternary.WhiteneckExposed

/-! Recording a directed opening one step closer to its source. -/
namespace Ternary.Violetcap
open Lower Chart
set_option maxHeartbeats 5740000
set_option maxRecDepth 5746

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck

/-- A pin is recorded at the centre before crossing the empty line. -/
structure Pin (L : List (Box d)) (z : Window d) (i j k : Fin d) (a : Ink) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  firm : Firm L [i,j,k] z
  hit : countAt L z = 2
  hi : ∃ u, axis z i = some u
  hj : ∃ u, axis z j = some u
  ask : tick L z k = 1
  edge : ∀ x r, countAt L (tile z i j k a x r) =
    if axis z k = some r then 0 else 2
  gap : ∀ r, axis z k ≠ some r → ∃ x y, axis z i ≠ some x ∧
    axis z j ≠ some y ∧ countAt L (tile z i j k x y r) = 0

def Signal (L : List (Box d)) (z : Window d) (i j k : Fin d) :=
  ∃ a, Pin L z i j k a

theorem hot_step (hc : tick L c k=1) (x : Ink) :
    tick L (child c k x) k=1 := by
  obtain ⟨u,hu⟩ := letter (tick_live hc)
  simpa only [tick,child,axis_put_self,put_twice,hu,reduceCtorEq,↓reduceIte] using hc

theorem change_base (hc : Firm L I c) (hz : shares I c z) : Firm L I z :=
  ⟨fun a ha w hw => hc.1 a ha w (hz.trans hw),fun w hw => hc.2 w (hz.trans hw)⟩

theorem turn (hc : Firm L [i,j,k] c) : Firm L [j,i,k] c := by
  have sub : [j,i,k] ⊆ [i,j,k] := by intro r hr; simp at hr ⊢; grind
  exact ⟨fun r hr w hw => hc.1 r (sub hr) w (hw.restrict sub),
    fun w hw => hc.2 w (hw.restrict sub)⟩

theorem tile_turn (ij : i≠j) (c : Window d) (k : Fin d) (x y t : Ink) :
    tile c j i k y x t=tile c i j k x y t := by
  unfold tile child
  exact put_comm _ i j _ _ ij

end Ternary.Violetcap
