import Ternary.WaxbillSquare

/-! At price 33 the maximum number of ordinary occurrences is ten. -/
namespace Ternary.Waxbill
open Lower Chart
set_option maxHeartbeats 2550000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem drop (h : Mixed A U) (n : A.length+U.length=33) (s : A.length=11) :
    C A 3=0 := by
  obtain ⟨p,z⟩ := (level33 h n).2.1 s
  have e (i v) : C (restrictList A i v) 2+
      C A 3*C (restrictList U i v) 4 ≤ C A 3 := by
    have u := Aracari.cap4 (letter h i v)
    have r := Aracari.section_cap A i v 2
    simp only [Nat.reduceAdd] at r
    by_cases t : C (restrictList U i v) 4=0
    · rw [t,Nat.mul_zero]; omega
    · have q := full_square (letter h i v) (cheap h n s i v) t
      rw [show C (restrictList U i v) 4=1 by omega,Nat.mul_one,q,Nat.zero_add]
      exact Nat.le_refl _
  have y : sumI (fun i => sum3 (fun v => C (restrictList A i v) 2))+
      sumI (fun i => C A 3*sum3 (fun v => C (restrictList U i v) 4)) ≤
      sumI (fun _ : Fin 5 => 3*C A 3*1) := by
    rw [←sumI_add]
    apply sumI_mono
    intro i
    have := e i 0
    have := e i 1
    have := e i 2
    simp only [sum3,Nat.mul_add]
    omega
  rw [sumI_mul (f:=fun _ : Fin 5 => 1),Myrtle.sumOne] at y
  simp only [sumI_mul,all_axes,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,z,
    Nat.mul_one,Nat.mul_add,Nat.mul_comm (C A 3) 10] at y
  omega

theorem exclude11 (h : Mixed A U) (n : A.length+U.length=33) : A.length≤10 := by
  have a := level33 h n
  by_cases s : A.length=11
  · obtain ⟨p,z⟩ := a.2.1 s
    have t := drop h n s
    have w (i v) : C (restrictList A i v) 4+6*C (restrictList U i v) 4=6 := by
      have c := Aracari.section_cap A i v 2
      simp only [Nat.reduceAdd] at c
      have r := letter h i v
      by_cases l : C (restrictList U i v) 4=0
      · exact (by have := blank_top r (cheap h n s i v) (by omega) l; omega)
      · have := separate r l
        have := Aracari.cap4 r
        omega
    have b : sumI (fun i => sum3 (fun v => C (restrictList A i v) 4))+
        sumI (fun i => 6*sum3 (fun v => C (restrictList U i v) 4)) =
        sumI (fun _ : Fin 5 => 18*1) := by
      rw [←sumI_add]
      congr 1
      funext i
      have := w i 0
      have := w i 1
      have := w i 2
      simp only [sum3]
      omega
    simp only [sumI_mul,all_axes,Myrtle.sumOne,Nat.reduceSub,Nat.reduceAdd] at b
    have := Kokako.size5 A
    omega
  · omega

end Ternary.Waxbill
