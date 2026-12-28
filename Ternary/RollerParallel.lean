import Ternary.RollerChoose

/-! Parallel warm heads and the initial five-cold move. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem parallel_five (ih : Room j 5 4 4)
    (g : Simple E) (h : Simple R) (m : E.length+R.length≤5) (w : R.length≤4)
    (u : 3≤R.length) (r : Alike R) (p : Conflict R) : Limit E R 4 := by
  have hl : Letters E R (3*1) := by
    apply level
    intro v
    have a := conflict_drop h p v
    have b := top E v
    exact step_room (almost_four j) g h v (by omega) (by omega)
  have a := open_sum g
  have b := open_sum h
  have t := conflict_zero p
  by_cases f : (cutSheets none E).length=0
  · apply star_turn hl (s:=6) _ (by omega)
    rw [List.length_eq_zero_iff.mp f]
    have hg : Simple (newly E) := by
      have hi := simple_in g h
      intro e he
      exact hi _ (List.mem_append_right _ (by simpa using he))
    simp only [incoming,Flycatcher.child,ite_true]
    exact triple_five (simple_down h none) hg (alike_down r) (by omega)
      (by rw [newly_size];omega)
  exact star_turn hl (star_room ih g h (by omega) (by omega)) (by omega)


theorem start_five (ri : Room j 5 4 4)
    (ih : ∀ C : List (Sheet j), Simple C → C.length≤5 → Limit C [] k)
    (q : 3≤k) (g : Simple E) (l : E.length≤5) (z : LiteralAt E) :
    Limit E [] k := by
  obtain ⟨e,he,x,hx⟩ := z
  obtain ⟨a,b⟩ := locked he hx
  have hl : Letters E [] (k+2*0) := by
    apply marked_cut x
    · exact ih _ (simple_down g _) (Nat.le_trans (child_le _ _) l)
    intro v hv
    have t := b v hv
    unfold count at t
    exact four_cold (cutSheets (some v) E) (simple_down g _) (by omega)
  have := open_sum g
  have w : openCount (j:=j) []=0 := rfl
  exact star_turn hl (star_room ri g (by simp [Simple])
    (by rw [List.length_nil];omega) (by rw [List.length_nil];omega)) (by omega)

end Ternary.Roller
