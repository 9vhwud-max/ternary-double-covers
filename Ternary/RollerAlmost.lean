import Ternary.RollerMixed

/-! Shortfall at most one for four labels if at most three are warm. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem parallel_four (ih : Room j 4 3 1)
    (g : Simple E) (h : Simple R) (m : E.length+R.length≤4) (w : R.length≤3)
    (u : 2≤R.length) (r : Alike R) (p : Conflict R) : Limit E R 1 := by
  have hl : Letters E R (3*0) := by
    apply level
    intro v
    have a := conflict_drop h p v
    have b := top E v
    exact step_room (short_room j) g h v (by omega) (by omega)
  have a := open_sum g
  have b := open_sum h
  have t := conflict_zero p
  by_cases f : (cutSheets none E).length=0
  · apply star_turn hl (s:=3) _ (by omega)
    rw [List.length_eq_zero_iff.mp f]
    have hg : Simple (newly E) := by
      have hi := simple_in g h
      intro e he
      exact hi _ (List.mem_append_right _ (by simpa using he))
    simp only [incoming,Flycatcher.child,ite_true]
    exact pair_four (simple_down h none) hg (alike_down r) (by omega)
      (by rw [newly_size];omega)
  exact star_turn hl (star_room ih g h (by omega) (by omega)) (by omega)

theorem almost_four (j) : Room j 4 3 1 := by
  induction j with
  | zero => exact fun _ _ _ _ _ _ => floor_case _ _ _
  | succ j ih =>
    intro E R g h m w
    by_cases t : R.length≤1
    · by_cases b : ∃ e∈E, ∃ f∈E, e≠f
      · obtain ⟨r,p,z⟩ := fixed_place g b
        exact move_limit p.carries (one_warm ih (mapped p g) (mapped p h)
          (by simpa using m) (by simpa using t) z)
      obtain ⟨Q,hq,v⟩ := compress_labels b
      have := v g
      exact use_limit (short (C:=Q) (W:=R) (by omega) (by omega)) hq (fun _ x => x)
        (by decide)
    by_cases r : Alike R
    · by_cases b : ∃ e∈R, ∃ f∈R, e≠f
      · obtain ⟨s,p,q⟩ := conflict r b
        exact move_limit p.carries (parallel_four ih (mapped p g) (mapped p h)
          (by simpa using m) (by simpa using w) (by rw [List.length_map];omega)
          (alike_map p r) q)
      obtain ⟨Q,hq,v⟩ := compress_labels b
      have := v h
      exact use_limit (short (C:=E) (W:=Q) (by omega) (by omega)) (fun _ x => x) hq
        (by decide)
    obtain ⟨s,p,q⟩ := divide h r
    exact move_limit p.carries (split_four ih (mapped p g) (mapped p h)
      (by simpa using m) (by simpa using w) q)

end Ternary.Roller
