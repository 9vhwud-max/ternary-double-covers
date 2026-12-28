import Ternary.FrigatebirdLight

/-! Parity and the all-axis price for thin mask lines. -/
namespace Ternary.Frigatebird
open Lower Chart
set_option maxHeartbeats 155000
set_option maxRecDepth 4096

open Joint hiding row D
open DawnMix Hillstar Woodhen
variable {A U : List (Box 4)}

theorem total_price (h : Mixed A U) (p : Root A U) (l : C U 1≤1) :
    102≤8*C A 2+6*C A 3+10+11*C U 1+8*C U 2 := by
  have z : sumI (fun _ : Fin 4 => 51*1) ≤
      sumI (fun i => dues A U*1 + 2*light A U i) := by
    apply sumI_mono
    intro i
    rw [Nat.mul_one,Nat.mul_one]
    exact (local_price h p (Nat.le_trans (degree_le U 1 i) l)).1
  simp only [sumI_add,sumI_mul,Myrtle.sumOne,light_sum,dues] at z
  omega

theorem eight (h : Mixed A U) (p : Root A U)
    (c : C A 2=8) (v : C U 1=0) :
    64≤4*C A 2+6*C A 3+3*C U 1+8*C U 2 := by
  rw [←light_sum]
  have z : sumI (fun _ : Fin 4 => 16*1) ≤ sumI (light A U) := by
    apply sumI_mono
    intro i
    have k := degree_le U 1 i
    have y := (local_price h p (i:=i) (by omega)).1
    unfold dues light at *
    omega
  rw [sumI_mul,Myrtle.sumOne] at z
  exact z

theorem three (h : Mixed A U) (p : Root A U)
    (c : C A 2=3) (t : C A 3=3) (v : C U 1=3) (w : C U 2=2) : False := by
  have eq (i : Fin 4) (r : Fin 3) :
      9*C (restrictList A i r) 0+10*C (restrictList A i r) 1+
        6*C (restrictList A i r) 2+(18*C (restrictList U i r) 0+
        12*C (restrictList U i r) 1)=54 := by
    apply Aracari.attain h (fun B => 9*C B 0+10*C B 1+6*C B 2)
      (fun B => 18*C B 0+12*C B 1) 54 (fun _ _ h' => price3 h') ?_ i r
    simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul]
    unfold Root at p
    omega
  have z : sumI (fun _ : Fin 4 => 3*1) ≤ sumI (D A 2) := by
    apply sumI_mono
    intro i
    have b := counts p i
    simp only [sum3] at b
    have y (r) : 10*C (restrictList A i r) 1+
        6*C (restrictList A i r) 2+(18*C (restrictList U i r) 0+
        12*C (restrictList U i r) 1)=54 := by
      have := (faces p i r).1
      have := eq i r
      omega
    have s : 7*D A 2 i+6*D A 3 i+12*D U 1 i+12*D U 2 i=45 := by
      have add {a b c d : Nat} (x : a=b) (y : c=d) : a+c=b+d := by rw [x,y]
      have f := add (add (y 0) (y 1)) (y 2)
      clear y eq
      omega
    clear b y eq
    omega
  rw [sumI_mul,Myrtle.sumOne,degree_sum] at z
  omega

end Ternary.Frigatebird
