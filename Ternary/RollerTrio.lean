import Ternary.RollerPair

/-! Three parallel heads bring the five-label all-warm loss down to six. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem triple_five (g : Simple W) (h : Simple C) (r : Alike W)
    (w : 3≤W.length) (m : W.length+C.length≤5) : Limit [] (W++C) 6 := by
  induction j with
  | zero => exact floor_case _ _ _
  | succ j ih =>
    by_cases u : ∃ e∈W, ∃ f∈W, e≠f
    · obtain ⟨t,o,q⟩ := conflict r u
      apply move_limit o.carries
      rw [List.map_nil,List.map_append]
      have a := mapped o g
      have b := mapped o h
      have z := simple_join a b
      have d : (W.map t.tag++C.map t.tag).length≤5 := by simpa using m
      have hl : Letters [] (W.map t.tag++C.map t.tag)
          (5+2*openCount (W.map t.tag++C.map t.tag)) := by
        refine ⟨count (W.map t.tag++C.map t.tag),by have := letters_sum z;omega,?_⟩
        intro v
        have hq := fewer a q (C.map t.tag) v
        unfold count at hq
        exact hot_cost (hot_four _) (simple_down z (some v)) (by omega)
      have hs := open_sum z
      have hx := charge a b q
      rw [List.length_map] at hx
      by_cases e : openCount (W.map t.tag++C.map t.tag)=0
      · refine star_turn hl (s:=6) ?_ (by omega)
        change Limit [] (incoming none [] (W.map t.tag++C.map t.tag)) 6
        simp only [incoming,Flycatcher.child,newly,ite_true,List.append_nil]
        rw [sheets_append]
        have t0 := open_sum a
        rw [conflict_zero q,List.length_map] at t0
        have t1 := child_le (C.map t.tag) none
        rw [List.length_map] at t1
        exact ih (simple_down a _) (simple_down b _) (alike_down (alike_map o r))
          (by omega) (by omega)
      by_cases f : openCount (W.map t.tag++C.map t.tag)=1
      · exact hot_star z (hot_four j) (by omega) hl (by omega)
      exact hot_star z (hot_three j) (by omega) hl (by omega)
    obtain ⟨Q,hq,v⟩ := compress_labels u
    have t := v g
    exact use_limit (hot_three _ _ (simple_join t.1 h) (by rw [List.length_append];omega))
      (fun _ x => x) (extend_small hq) (by decide)

end Ternary.Roller
