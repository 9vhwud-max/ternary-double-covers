import Ternary.HubExLines

namespace Ternary.Active.Refine.Foot.Offset.HubEx
open Chart Lower Corner Cascade RG SupportCode OuterPay Cycle Front
attribute [local instance] Mixed.eachCut
variable {i j : Fin 5} {x : Window 5}

open scoped Classical

/-- All red lines here are pure strained. The line degree sum 12
forces a strained triple rather than just a red one. -/
theorem purity (r : Red L i x) : pure L i (put x i none) := by
  have f := (fieldBit i x).symm.trans (active r.1).1.1
  have a := starTable f
  have t := (a.2.2.2.2 ((redIff i x).mp r)).2
  have j : crowd L (put x i none) = 1 := by rw [degreeAt,a.1]
  have small : allAt i (quoteAt L) (put x i none) < 36 := by rw [shift]; exact r.2
  obtain ⟨p,q,v,g,l,e,b,u,_,_,_,_,st,w,h⟩ :=
    Front.data double cap (keep (live f) none) (star f)
  have deg (m : Cut) : (if count L (put x i m) = 0 then 1 else
      T (put x i m)) = T (put x i m) := by
    have k : K (put x i m) ≠ 0 := by rw [inK f]; decide
    rw [mass _ k]
    rcases atZero _ k with ⟨z,one⟩|n
    · simp [z,one]
    simp [n]
  have total := h id 1 0
  simp only [id_eq,Nat.zero_mul,Nat.add_zero,put_twice,degreeAt,allAt,deg] at total
  unfold allAt at t
  have no (m : Cut) : surplusMark L (put x i m) = 0 := by
    have k : K (put x i m) ≠ 0 := by rw [inK f]; decide
    rw [surplusMark,mass _ k]
    exact Nat.sub_eq_zero_of_le ((binary _).2 k).1
  have mass0 := h (fun _ => 0) 0 1
  simp only [put_twice,allAt,no,Nat.zero_add,ite_self,Nat.one_mul,
    sum4,sum3] at mass0
  have eq : p+q+v=11 := by omega
  have pay := (Front.table l e b u).2 (by omega)
  have pp := (pay.2.2.2.2.2 (by omega)).1
  have pat : pattern p q v := by unfold pattern; omega
  apply pure_of_early double cap (st j (by omega) pat)
  rintro ⟨k,_,_,m,_,lt⟩
  exact Nat.not_lt_of_ge (allRank m k) lt

theorem goldIff (i : Fin 5) (x : Window 5) : Gold L i x ↔ redBit i x = 1 := by
  constructor
  · intro g; exact (redIff i x).mp g.1
  intro p
  have r := (redIff i x).mpr p
  exact ⟨r,none,purity r⟩

theorem allGold (i : Fin 5) : Gold L i center := (goldIff i center).mpr (redStar i)

theorem redValue (x : Window 5) : Front.degree L x = redCount x ∧ Front.rich L x = redCount x := by
  constructor <;> apply congrArg sumI <;> funext i
  · have z : redBit i x ≤ 1 := (lines i x).2.2.2
    by_cases e : Red L i x
    · rw [ite_eq_left e,(redIff i x).mp e]
    have n := mt (redIff i x).mpr e
    rw [ite_eq_right e]; omega
  · have z : redBit i x ≤ 1 := (lines i x).2.2.2
    by_cases e : Gold L i x
    · rw [ite_eq_left e,(goldIff i x).mp e]
    have n := mt (goldIff i x).mpr e
    rw [ite_eq_right e]; omega

end Ternary.Active.Refine.Foot.Offset.HubEx
