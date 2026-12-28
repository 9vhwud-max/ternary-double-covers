import Ternary.RollerPlace

/-! The sharp one-unit loss for three arbitrary outstanding labels. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

def Hot (j n k : Nat) := ∀ W : List (Sheet j),
  Simple W → W.length≤n → Limit [] W k

theorem hot_letter {n a b : Nat} (x : Fin 3)
    {e : Sheet (j+1)} (he : e∈R) (hf : e.1=some (.one x))
    (g : Simple R) (l : R.length≤n+1) (h : Hot j (n+1) a) (t : Hot j n b) :
    Letters [] R (a+2*b) := by
  apply marked_cut x
  · exact h _ (simple_down g _) (Nat.le_trans (child_le _ _) l)
  intro v hv
  have hh := (locked he hf).2 v hv
  exact t _ (simple_down g _) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hh l))

theorem hot_star {n t s : Nat} (g : Simple R) (h : Hot j n s)
    (l : (cutSheets none R).length≤n) (hl : Letters [] R t)
    (p : t+s+openCount R≤2*k+1) : Limit [] R k := by
  apply star_turn hl _ p
  simpa [incoming,Flycatcher.child,newly,cutSheets] using
    h _ (simple_down g none) l

theorem hot_two (j) : Hot j 2 0 := by
  intro W _ h
  exact short (by simp;omega) h

theorem hot_three (j) : Hot j 3 1 := by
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
      have m : (W.map r.tag).length≤3 := by simpa using l
      have b := hot_letter x he hx s m ih (hot_two j)
      have h := open_sum s
      have t := (locked he hx).1
      by_cases w : openCount (W.map r.tag)=0
      · exact hot_star s ih (by omega) b (by omega)
      exact hot_star s (hot_two j) (by omega) b (by omega)
    obtain ⟨Q,hq,h⟩ := compress_labels a
    have hs := h g
    exact use_limit (hot_two _ Q hs.1 (by omega)) (fun _ x => x) hq (by decide)

end Ternary.Roller
