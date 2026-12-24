import Ternary.ThornShelf
import Ternary.ThornWords

/-! An end-rank fee and uniform bounds on actual restrictions. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {A : List (Box 4)}

theorem band_size (A : List (Box 4)) : (band (table A)).tot=A.length :=
  (band_count _).trans (mass_table A)

theorem tri_size (A : List (Box 4)) : (tri (table A)).tot=A.length :=
  (tri_count _).trans (mass_table A)

theorem thin_case (h : Double A) (w : (band (table A)).tot ≤ 22) :
    band (table A) ∈ thin := by
  have := four_exact.2 _ h
  rw [band_size] at w
  rcases (show A.length=21 ∨ A.length=22 by omega) with e|e
  · exact (small21 h e).low
  · exact (small22 h e).low

theorem fair_case (h : Double A) : Fair (band (table A)).grade := by
  have a := four_exact.2 _ h
  have b := Yarrow.first_three h
  have c := (Yarrow.layers4 h).1
  unfold C at b c
  rw [rank_table A (fun k => if k=0 then 1 else 0),
    rank_table A (fun k => if k=1 then 1 else 0)] at b c
  rw [rank_table A (fun k => if k=2 then 1 else 0)] at b
  have e := (grade_tot (band (table A))).trans (band_size A)
  refine ⟨by rwa [e],?_,?_,?_,?_⟩
  · rw [band_ranks]; simpa [Grade.tax] using b
  · rw [band_ranks]; simpa using c
  · rw [e]
    intro w
    rcases (show A.length=21 ∨ A.length=22 by omega) with t|t
    · rw [(small21 h t).cost]; decide +kernel
    · exact (small22 h t).cost
  · rw [e]
    exact fun w => (small21 h w).cost

theorem band_pay (h : Double A) : 48 ≤ 2*(band (table A)).tot+(band (table A)).r.h := by
  have a := fair_case h
  by_cases e : (band (table A)).grade.total ≤ 22
  · have g := a.full e
    rw [grade_tot] at g
    exact g
  have b := a.bill
  have v := volume_table h
  have r : 26 ≤ (band (table A)).grade.total + (band (table A)).grade.r := by
    rw [band_ranks] at b ⊢
    simp only [P0,Grade.tax,Grade.total,vol4] at b v ⊢
    omega
  rw [← grade_tot]
  change 48 ≤ 2*(band (table A)).grade.total + (band (table A)).grade.r
  omega

theorem tri_pay (h : Double A) : 48 ≤ 2*(tri (table A)).tot+(tri (table A)).d.t := by
  rw [tri_size,← band_size]
  exact band_pay h

theorem j_small (h : Double A) (l : Jlink (band (table A))) (w : (band (table A)).tot ≤ 22) :
    Jcheap (band (table A)) := by
  have := four_exact.2 _ h
  rw [band_size] at w
  rcases (show A.length=21 ∨ A.length=22 by omega) with e|e
  · exact ((small21 h e).j l).2
  · exact (small22 h e).spec l

end Ternary.Thorn
