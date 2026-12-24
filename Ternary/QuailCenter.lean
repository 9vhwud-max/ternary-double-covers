import Ternary.QuailStrip

/-! The rank-zero tallies and the cost of a blank axis with no light letter. -/
namespace Ternary.Quail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z}
variable {n : Nat} {A : List (Box (n+1))}

variable {u : Fin (n+1)} {g : Fin (n+1) → Z}

theorem vacancies (A : List (Box (n+1))) (i : Fin (n+1)) :
    sum3 (fun v => C (restrictList A i v) 0) = C A 0 + 2*Xi A i := by
  rw [per_axis]
  simp only [C,Xi,← total_scale,← total_plus]
  apply congrArg (total A); funext x
  rw [pairs_shrink x i]
  cases axis x i <;> simp [isPair] <;> grind

theorem center_two (H : Hub A u g) (v : Z) :
    C (restrictList A u v) 0 = 2 := by
  have p (w : Z) : C (restrictList A u w) 0 ≤ 2 := by
    have := one_cut A u w
    have := low_mod (restrict_double H.double u w)
    have := H.noPoints
    have := H.center
    omega
  have s := vacancies A u
  rw [H.noPoints,H.center] at s
  have := p 0; have := p 1; have := p 2
  simp only [sum3] at s
  rcases three v with rfl|rfl|rfl <;> omega

theorem blank_zero (H : Hub A u g) (i : Fin (n+1)) (a : i ≠ u) (v : Z) :
    C (restrictList A i v) 0 = 0 := by
  have t := one_cut A i v
  rw [H.noPoints,H.rest i a] at t
  omega

theorem incidence (A : List (Box (n+1))) (i : Fin (n+1)) :
    2*C A 2 + C A 1 ≤ Xi A i + sum3 (fun v => C (restrictList A i v) 1) +
      2*sum3 (fun v => C (restrictList A i v) 2) := by
  rw [per_axis,per_axis]
  simp only [C,Xi,← total_scale,← total_plus]
  apply total_le; intro x _
  rw [pairs_shrink x i]
  cases axis x i <;> simp [isPair] <;> grind

end Ternary.Quail
