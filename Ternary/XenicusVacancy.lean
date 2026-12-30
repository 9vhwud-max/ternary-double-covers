import Ternary.XenicusCorner

/-! Parallel pressure forced by the absence of points. -/
namespace Ternary.Xenicus
open Lower Chart
set_option maxHeartbeats 5560000
set_option maxRecDepth 5566

open Meadowlark Copperbird
open Joint hiding row
open Sora Myrtle Hazel
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}

theorem urgent (h : StarLit B) (a : C B 0=0) :
    ∃ i, 3≤Xi B i ∧ Xi B i%2=1 := by
  have e : units B (corner (d+1))=[] := by
    rw [← List.length_eq_zero_iff,point_count,a]
  have nt : Chart.stars (corner (d+1))≠0 := by simp [corner,Chart.stars]
  obtain ⟨i,p,g⟩ := Meadowlark.odd h _ nt e
  have u := degree_bounds _ _ (edge_pair B _ i) (degrees h _ e i p) g 0
  exact ⟨i,by rw [← line_count]; omega,by rw [← line_count]; exact g⟩

theorem line_floor (h : StarLit B) (a : C B 0=0) : 3≤C B 1 := by
  obtain ⟨i,p,_⟩ := urgent h a
  have z := sumI_ge (Xi B) i
  rw [sum_Xi] at z
  omega

theorem square_loss {B : List (Box 2)} (h : StarLit B) :
    C B 2+3≤B.length+C B 0/2 := by
  have r : C B 0+C B 1+C B 2=B.length := by
    have e : C B 0+C B 1+C B 2=total B (fun _ => 1) := by
      simp only [C,←total_plus]
      apply congrArg (total B)
      funext x
      have := pairs_le x
      split <;> split <;> split <;> omega
    rw [total_const] at e
    omega
  by_cases z : C B 0=0
  · have := line_floor h z; omega
  have := point_even h
  omega

end Ternary.Xenicus
