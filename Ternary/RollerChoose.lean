import Ternary.RollerThinCut

/-! Choosing the color of the fixed permission according to the number of warm labels. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem cold_first (ih : Room j 5 4 4)
    (g : Simple E) (h : Simple R) (m : E.length+R.length≤5) (w : R.length≤2)
    (t : 0<R.length) (z : LiteralAt E) : Limit E R 4 := by
  obtain ⟨e,he,x,hx⟩ := z
  obtain ⟨hp,hq⟩ := locked he hx
  have := open_sum g
  have := open_sum h
  by_cases f : openCount R=0
  · have q := light_letters ih g h m (by omega) (by omega) (by omega)
    exact star_turn q (star_room ih g h (by omega) (by omega)) (by omega)
  have hl : Letters E R (4+2*1) := by
    apply marked_cut x
    · exact step_room ih g h x (by have := top E x;have := top R x;omega)
        (by have := top R x;omega)
    intro v hv
    have a := hq v hv
    have b := top R v
    exact step_room (almost_four j) g h v (by omega) (by omega)
  exact star_turn hl (star_room (almost_four j) g h (by omega) (by omega)) (by omega)

theorem warm_first (ih : Room j 5 4 4)
    (g : Simple E) (h : Simple R) (m : E.length+R.length≤5) (w : R.length≤4)
    (t : 3≤R.length) (z : Split R) : Limit E R 4 := by
  obtain ⟨⟨e,he,x,hx⟩,a⟩ := z
  obtain ⟨hp,hq⟩ := locked he hx
  have := open_sum g
  have := open_sum h
  by_cases f : openCount R=1
  · have q := light_letters ih g h m w (by omega) (by omega)
    exact star_turn q (star_room (fourth j) g h (by omega) (by omega)) (by omega)
  have hl : Letters E R (4+2*1) := by
    apply marked_cut x
    · exact step_room ih g h x (by have := top E x;have := top R x;omega)
        (by have := top R x;omega)
    intro v hv
    have b := hq v hv
    have c := top E v
    exact step_room (almost_four j) g h v (by omega) (by omega)
  by_cases b : openCount R=2
  · exact star_turn hl (star_room (hot_room j) g h (by omega) (by omega)) (by omega)
  exact star_turn hl (star_room (short_room j) g h (by omega) (by omega)) (by omega)

end Ternary.Roller
