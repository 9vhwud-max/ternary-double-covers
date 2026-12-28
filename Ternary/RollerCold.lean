import Ternary.RollerAlmost

/-! Use the one-unit allowance only in the star child. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem fourth (j) : Room j 4 4 4 := by
  intro E R g h m w
  by_cases a : R.length≤3
  · exact enlarge (almost_four _ E R g h m a) (by decide)
  have b : E=[] := List.length_eq_zero_iff.mp (by omega)
  subst E
  exact hot_four _ _ h w

theorem four_cold (C : List (Sheet j)) (g : Simple C) (m : C.length≤4) :
    Limit C [] 0 := by
  induction j with
  | zero => exact floor_case _ _ _
  | succ j ih =>
    by_cases b : ∃ e∈C, ∃ f∈C, e≠f
    · obtain ⟨r,p,z⟩ := fixed_place g b
      apply move_limit p.carries
      rw [List.map_nil]
      obtain ⟨e,he,x,hx⟩ := z
      have h := mapped p g
      have l : (C.map r.tag).length≤4 := by simpa using m
      have a := (locked he hx).1
      have hl : Letters (C.map r.tag) [] (3*0) :=
        level (fun v => ih _ (simple_down h (some v)) (Nat.le_trans (child_le _ _) l))
      have t := open_sum h
      have w : openCount (j:=j) []=0 := rfl
      exact star_turn hl (star_room (almost_four j) h (by simp [Simple])
        (by rw [List.length_nil];omega) (by rw [List.length_nil];omega)) (by omega)
    obtain ⟨Q,hq,v⟩ := compress_labels b
    have := v g
    exact use_limit (short (C:=Q) (W:=[]) (by simp;omega) (by simp)) hq
      (fun _ x => x) (by decide)

end Ternary.Roller
