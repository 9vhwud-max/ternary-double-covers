import Ternary.TakaheBalance

/-! The cost-thirty-three candidate with seventeen ordinary occurrences is impossible. -/
namespace Ternary.Takahe
open Lower Chart
set_option maxHeartbeats 2540000
set_option maxRecDepth 4096

open Joint hiding row D
open DawnMix Hillstar Woodhen
variable {A U : List (Box 5)}

theorem triple_masks (h : Mixed A U)
    (s : C A 0+C A 1+C A 2+C A 3=0)
    (u : C U 0=1) (v : C U 1=5) (w : C U 2=10) :
    180 ≤ 16*C A 4+18*C U 3 := by
  have y (i t) : Base (restrictList A i t) (restrictList U i t) := by
    have k := Aracari.attain h (fun B => 3*C B 0+2*C B 1)
      (fun B => 6*C B 0) 6 (fun _ _ h' => triangle h') (by
        simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul]
        omega) i t
    have f := Aracari.attain h (fun B => 2*C B 0+2*C B 1+C B 2)
      (fun B => 4*C B 0+2*C B 1) 12 (fun _ _ h' => Woodhen.price4 h') (by
        simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul]
        omega) i t
    have a := Aracari.section_cap A i t 0
    have b := Aracari.section_cap A i t 1
    have c := Aracari.section_cap A i t 2
    simp only [Nat.reduceAdd] at a b c
    unfold Base; omega
  have z : sumI (fun _ : Fin 5 => 54*1) ≤
      (sumI (fun i => 2*sum3 (fun t => C (restrictList A i t) 3)))+
      (sumI (fun i => 3*sum3 (fun t => C (restrictList U i t) 2))) := by
    rw [←sumI_add]
    apply sumI_mono
    intro i
    have p (t) := balance (letter h i t) (y i t)
    have := p 0
    have := p 1
    have := p 2
    simp only [sum3]
    omega
  simp only [sumI_mul,all_axes,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at z
  have k : sumI (fun _ : Fin 5 => 54)=270 := by decide
  omega

theorem no17 (h : Mixed A U) (n : A.length+U.length=33) :
    A.length≤16 := by
  have e := (Brambling.level33 h n).1
  by_cases g : A.length=17
  · obtain ⟨a,b,c,t,x,_,u,v,w,z,_⟩ := Brambling.seventeen h n g
    have := triple_masks h (by omega) u v w
    omega
  · omega

end Ternary.Takahe
