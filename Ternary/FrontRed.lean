import Ternary.FrontTables
import Ternary.PeakPay

namespace Ternary.Active.Refine.Foot.Offset.Front
open Chart Lower Corner Cascade RG SupportCode OuterPay
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}

def ask36 (t : Nat) := if t=1 then 36 else if t=2 then 18 else 12

noncomputable def backing (L : List (Box d)) : Return d :=
  fun _ x => if crowd L x = 1 then 6 * late L x else 0

noncomputable def pay36 (L : List (Box d)) : Schedule d :=
  fun i x t => tariff t + step t * (if Red L i x then 1 else 0) +
    rise t * (if Gold L i x then 1 else 0)

theorem line36 (h : Double L) (w : Five L) (s : serves L i x) (z : count L x = 0) :
    allAt i (draw L ask36 i) x ≤ allAt i (give L (pay36 L) 3 (backing L) i) x := by
  apply charge h s z
  · intro u; funext n; simp only [pay36,red_fixed,gold_fixed]
  obtain ⟨p,q,v,g,l,a,b,u,c,d2,even,weak,str,eq,r⟩ := data h w s z
  rw [r]
  have := table l a b u
  have t1 := floor p l (by omega)
  have t2 := floor q (by omega) (by omega)
  have t3 := floor v (by omega) u
  unfold pay36 ask36
  by_cases one : crowd L x = 1
  · rw [ite_eq_left one]
    obtain ⟨ar,_,plain,extra,_⟩ := this.2 (c one)
    by_cases ng : g=0
    case neg => omega
    by_cases low : tariff p + tariff q + tariff v < 36
    case neg => omega
    have re : Red L i x := ⟨weak one ng (by
      apply Nat.lt_of_not_ge;intro e;have := (plain e).1;omega),by omega⟩
    rw [ite_eq_left re]
    obtain ⟨cond,tied,funded⟩ := extra low
    by_cases go : Gold L i x
    · rw [ite_eq_left go]; omega
    rcases cond with ok|pat
    · omega
    have lateHere : Late L x := by
      apply Classical.byContradiction;intro n
      exact go ⟨re,axis x i,by rw [put_back]; exact pure_of_early h w (str one ng pat) n⟩
    simp only [backing,one,late,lateHere,ite_true]
    omega
  rw [ite_eq_right one]
  split
  · rename_i two
    have := this.1 (d2 two)
    omega
  omega

theorem out36 (m : count L x ≠ 0) :
    sumI (fun i => give L (pay36 L) 3 (backing L) i x) =
      tariff (crowd L x) * crowd L x + step (crowd L x) * degree L x +
      rise (crowd L x) * rich L x + 3 * surplusMark L x * crowd L x := by
  rw [issue _ _ _ m]
  have f (i) : pay36 L i x (crowd L x) * vote L x i =
      tariff (crowd L x) * vote L x i +
      step (crowd L x) * (if Red L i x then 1 else 0) +
      rise (crowd L x) * (if Gold L i x then 1 else 0) := by
    by_cases e : serves L i x
    · simp [pay36,vote,e]
    have r : ¬Red L i x := fun t => e (active t.1)
    have g : ¬Gold L i x := fun t => r t.1
    simp [pay36,vote,r,g]
  rw [funext f]
  simp only [sumI_add,sumI_mul,degree,rich,crowd]

end Ternary.Active.Refine.Foot.Offset.Front
