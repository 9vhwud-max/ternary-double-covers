import Ternary.RollerRoom

/-! One distinguished letter absorbs all the four-label loss. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem one_warm (ih : Room j 4 3 1)
    (g : Simple E) (h : Simple R) (m : E.length+R.length≤4) (w : R.length≤1)
    (z : LiteralAt E) : Limit E R 1 := by
  obtain ⟨e,he,x,hx⟩ := z
  obtain ⟨hp,hq⟩ := locked he hx
  have hl : Letters E R (1+2*0) := by
    apply marked_cut x
    · exact step_room ih g h x (by have := top E x;have := top R x;omega)
        (by have := top R x;omega)
    intro v hv
    have t := hq v hv
    have a := top R v
    exact short (by unfold count at *;omega) (by unfold count at *;omega)
  have := open_sum g
  have := open_sum h
  exact star_turn hl (star_room ih g h (by omega) (by omega)) (by omega)

theorem split_four (ih : Room j 4 3 1)
    (g : Simple E) (h : Simple R) (m : E.length+R.length≤4) (w : R.length≤3)
    (z : Split R) : Limit E R 1 := by
  obtain ⟨⟨e,he,x,hx⟩,a⟩ := z
  obtain ⟨hp,hq⟩ := locked he hx
  have hl : Letters E R (1+2*0) := by
    apply marked_cut x
    · exact step_room ih g h x (by have := top E x;have := top R x;omega)
        (by have := top R x;omega)
    intro v hv
    have t := hq v hv
    have b := top E v
    exact step_room (short_room j) g h v (by omega) (by omega)
  have := open_sum g
  have := open_sum h
  by_cases b : openCount R=1
  · exact star_turn hl (star_room ih g h (by omega) (by omega)) (by omega)
  exact star_turn hl (star_room (short_room j) g h (by omega) (by omega)) (by omega)

end Ternary.Roller
