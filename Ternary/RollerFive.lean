import Ternary.RollerParallel

/-! A controlled loss of three at five initial permissions. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem almost_five (j) : Room j 5 4 4 := by
  induction j with
  | zero => exact fun _ _ _ _ _ _ => floor_case _ _ _
  | succ j ih =>
    intro E R g h m w
    by_cases t : R.length≤2
    · by_cases b : ∃ e∈E, ∃ f∈E, e≠f
      · obtain ⟨r,p,z⟩ := fixed_place g b
        apply move_limit p.carries
        by_cases l : R.length=0
        · rw [List.length_eq_zero_iff.mp l,List.map_nil]
          exact start_five ih (fun C u n => ih C [] u (by simp [Simple])
            (by simpa using n) (by simp)) (by decide) (mapped p g)
            (by rw [List.length_map];omega) z
        exact cold_first ih (mapped p g) (mapped p h) (by simpa using m)
          (by simpa using t) (by rw [List.length_map];omega) z
      obtain ⟨Q,hq,v⟩ := compress_labels b
      have := v g
      exact use_limit (short (C:=Q) (W:=R) (by omega) t) hq (fun _ x => x)
        (by decide)
    by_cases r : Alike R
    · by_cases b : ∃ e∈R, ∃ f∈R, e≠f
      · obtain ⟨s,p,q⟩ := conflict r b
        exact move_limit p.carries (parallel_five ih (mapped p g) (mapped p h)
          (by simpa using m) (by simpa using w) (by rw [List.length_map];omega)
          (alike_map p r) q)
      obtain ⟨Q,hq,v⟩ := compress_labels b
      have := v h
      exact use_limit (short (C:=E) (W:=Q) (by omega) (by omega)) (fun _ x => x) hq
        (by decide)
    obtain ⟨s,p,q⟩ := divide h r
    exact move_limit p.carries (warm_first ih (mapped p g) (mapped p h)
      (by simpa using m) (by simpa using w) (by rw [List.length_map];omega) q)

theorem five_cold (C : List (Sheet j)) (g : Simple C) (m : C.length≤5) :
    Limit C [] 3 := by
  induction j with
  | zero => exact floor_case _ _ _
  | succ j ih =>
    by_cases b : ∃ e∈C, ∃ f∈C, e≠f
    · obtain ⟨r,p,z⟩ := fixed_place g b
      apply move_limit p.carries
      rw [List.map_nil]
      exact start_five (almost_five j) ih (by decide) (mapped p g) (by simpa using m) z
    obtain ⟨Q,hq,v⟩ := compress_labels b
    have := v g
    exact use_limit (short (C:=Q) (W:=[]) (by simp;omega) (by simp)) hq
      (fun _ x => x) (by decide)

end Ternary.Roller
