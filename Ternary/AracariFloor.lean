import Ternary.AracariBalance

/-! The mixed floor on six axes via a contradiction in the two mask ranks. -/
namespace Ternary.Aracari
open Lower Chart
set_option maxHeartbeats 2530000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 6)}

theorem low {i : Fin 6} {v : Fin 3}
    (h : Mixed A U) (s : C A 0+C A 1+C A 2+C A 3=0)
    (p : 18*C A 0+16*C A 1+8*C A 2 +
      (36*C U 0+12*C U 1) = 108) :
    C (restrictList A i v) 0+C (restrictList A i v) 1+C (restrictList A i v) 2=0 ∧
    C (restrictList U i v) 0=1 := by
  have a := section_cap A i v 0
  have b := section_cap A i v 1
  have c := section_cap A i v 2
  simp only [Nat.reduceAdd] at a b c
  have q := tri6_eq h p i v
  omega

/-- A cost of at most 63 would force ten square masks but only
five line masks on every letter section. -/
theorem section63 (h : Mixed A U) (n : A.length+U.length≤63)
    (i : Fin 6) (v : Fin 3) :
    C (restrictList U i v) 1=5 ∧ C (restrictList U i v) 2=10 := by
  obtain ⟨s,m,p,q⟩ := tight63 h n
  obtain ⟨b,u⟩ := low (i:=i) (v:=v) h s p
  have r : C (restrictList U i v) 3=0 := by
    have y := section_cap U i v 3
    simp only [Nat.reduceAdd] at y
    omega
  exact (Brambling.lock (letter h i v) b u r (plus6_eq h q i v)).2.2

theorem floor6 (h : Mixed A U) : 64 ≤ A.length+U.length := by
  apply Nat.le_of_not_gt
  intro e
  have n : A.length+U.length≤63 := by omega
  have m := (tight63 h n).2.1
  have y := all_axes U 1
  have z := all_axes U 2
  have a (i v) := (section63 h n i v).1
  have b (i v) := (section63 h n i v).2
  simp only [a,b,sum3,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] at y z
  have q : sumI (fun _ : Fin 6 => 15)=90 := by decide
  have r : sumI (fun _ : Fin 6 => 30)=180 := by decide
  omega

end Ternary.Aracari
