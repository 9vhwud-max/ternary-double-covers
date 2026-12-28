import Ternary.RollerAlike

/-! Four all-warm labels cost at most three if a pair of heads agree. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem sheets_append (u : Cut) (R E : List (Sheet (j+1))) :
    cutSheets u (R++E) = cutSheets u R++cutSheets u E := by
  induction R with
  | nil => rfl
  | cons e R ih =>
    rw [List.cons_append,cutSheets,cutSheets,ih]
    split <;> rfl

theorem simple_join (g : Simple C) (h : Simple W) : Simple (C++W) := by
  intro e he
  exact (List.mem_append.mp he).elim (g _) (h _)

theorem extend_small {Q : List (Sheet j)} (g : W ⊆ Q) : W++C ⊆ Q++C := by
  intro e he
  exact (List.mem_append.mp he).elim (fun x => List.mem_append_left _ (g x))
    (List.mem_append_right _)

theorem fewer (g : Simple R) (p : Conflict R) (E : List (Sheet (j+1))) (v : Fin 3) :
    count (R++E) v<(R++E).length := by
  have x := conflict_drop g p v
  have y := child_le E (some v)
  unfold count at *
  rw [sheets_append,List.length_append,List.length_append]
  omega

theorem charge (g : Simple R) (h : Simple E) (p : Conflict R) :
    openCount (R++E)≤E.length := by
  have := open_sum g
  have := conflict_zero p
  have v := open_sum (simple_join g h)
  rw [sheets_append,List.length_append,List.length_append] at v
  omega

theorem pair_four (g : Simple W) (h : Simple C) (r : Alike W)
    (w : 2≤W.length) (m : W.length+C.length≤4) : Limit [] (W++C) 3 := by
  cases j with
  | zero => exact floor_case _ _ _
  | succ j =>
    by_cases u : ∃ e∈W, ∃ f∈W, e≠f
    · obtain ⟨t,o,q⟩ := conflict r u
      apply move_limit o.carries
      rw [List.map_nil,List.map_append]
      have a := mapped o g
      have b := mapped o h
      have z := simple_join a b
      have d : (W.map t.tag++C.map t.tag).length≤4 := by simpa using m
      have hl : Letters [] (W.map t.tag++C.map t.tag) (3*1) := by
        apply level
        intro v
        have hq := fewer a q (C.map t.tag) v
        unfold count at hq
        exact hot_three _ _ (simple_down z _) (by omega)
      have hs := open_sum z
      have hx := charge a b q
      rw [List.length_map] at hx
      by_cases e : openCount (W.map t.tag++C.map t.tag)=0
      · exact hot_star z (hot_four j) (by omega) hl (by omega)
      exact hot_star z (hot_three j) (by omega) hl (by omega)
    obtain ⟨Q,hq,v⟩ := compress_labels u
    have t := v g
    exact use_limit (hot_three _ _ (simple_join t.1 h) (by rw [List.length_append];omega))
      (fun _ x => x) (extend_small hq) (by decide)

end Ternary.Roller
