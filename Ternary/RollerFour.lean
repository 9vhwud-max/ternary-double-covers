import Ternary.RollerHot

/-! Pay at most four for an unrestricted all-warm list of length four. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem hot_cost (h : Hot j 4 4) (g : Simple W) (m : W.length≤4) :
    Limit [] W W.length := by
  by_cases b : W.length=4
  · exact enlarge (h _ g m) (by omega)
  by_cases w : W.length=3
  · exact enlarge (hot_three _ _ g (by omega)) (by omega)
  exact enlarge (hot_two _ _ g (by omega)) (Nat.zero_le _)

theorem zero_open (h : Simple R) (m : R.length≤4) (p : openCount R=0)
    (t : Hot j 4 4) : Letters [] R 4 := by
  have := letters_sum h
  exact ⟨count R,by omega,fun v => hot_cost t (simple_down h _)
    (Nat.le_trans (child_le _ _) m)⟩

theorem hot_four (j) : Hot j 4 4 := by
  induction j with
  | zero => exact fun _ _ _ => floor_case _ _ _
  | succ j ih =>
    intro W g l
    by_cases a : ∃ e∈W, ∃ f∈W, e≠f
    · obtain ⟨r,p,z⟩ := fixed_place g a
      apply move_limit p.carries
      rw [List.map_nil]
      obtain ⟨e,he,x,hx⟩ := z
      have s := mapped p g
      have m : (W.map r.tag).length≤4 := by simpa using l
      have b := hot_letter x he hx s m ih (hot_three j)
      have h := open_sum s
      have t := (locked he hx).1
      by_cases w : openCount (W.map r.tag)=0
      · exact hot_star s ih (by omega) (zero_open s m w ih) (by omega)
      by_cases q : openCount (W.map r.tag)≤2
      · exact hot_star s (hot_three j) (by omega) b (by omega)
      exact hot_star s (hot_two j) (by omega) b (by omega)
    obtain ⟨Q,hq,h⟩ := compress_labels a
    have hs := h g
    exact use_limit (hot_two _ Q hs.1 (by omega)) (fun _ x => x) hq (by decide)

end Ternary.Roller
