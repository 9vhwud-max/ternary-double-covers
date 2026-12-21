import Ternary.HubExPath

namespace Ternary.Active.Refine.Foot.Offset.HubEx
open Chart Lower Corner Cascade RG SupportCode OuterPay Cycle Front
attribute [local instance] Mixed.eachCut
variable {i j : Fin 5} {x : Window 5}

open scoped Classical

theorem fieldBit (i : Fin 5) (x : Window 5) : field L i x % 2 = F i x := by
  have h : field L i x = field (wide 5) i x + field (masks 5) i x +
      field (masks 5) i x := by simp [L,field,total,Nat.add_assoc]
  rw [←flag]; omega

theorem constant (a : F i x = 1) (v : Cut) : F i (put x i v) = 1 := by
  rw [←fieldBit,field_self,fieldBit,a]

theorem allRank (i j : Fin 5) : rank L i ≤ rank L j := by
  by_cases n : i = j
  · rw [n]; exact Nat.le_refl _
  apply ordered
  exact ⟨center,none,by rw [fieldBit,(mainFlags i).1],
    by rw [fieldBit,fieldBit,(mainFlags i).2 j n,(mainFlags j).1]; decide⟩

theorem inK (a : F i x = 1) (v : Cut) : K (put x i v) = 1 :=
  (cell i _ (constant a v)).1

theorem star (a : F i x = 1) : count L (put x i none) = 0 := by
  rw [mass _ (by rw [inK a]; decide),(cell i x a).2]

theorem live (a : F i x = 1) : serves L i x :=
  ⟨⟨by rw [fieldBit,a],fun j _ => allRank i j⟩,none,star a⟩

theorem activity (i : Fin 5) (x : Window 5) : vote L x i = F i x := by
  by_cases a : F i x = 1
  · rw [a]; exact ite_eq_left (live a)
  have n : ¬ serves L i x := fun s => a ((fieldBit i x).symm.trans s.1.1)
  have := fieldBit i x
  exact (show vote L x i = 0 from ite_eq_right n).trans (by omega)

theorem degreeAt (x : Window 5) : crowd L x = T x := by
  unfold crowd T
  exact congrArg sumI (funext (fun i => activity i x))

theorem closed : ClosedOn L K := by
  intro x i a v
  have t := (fieldBit i x).symm.trans a.1.1
  rw [inK t,(cell i x t).1]

theorem reach (x : Window 5) (k : K x ≠ 0) : Walk L root x := by
  suffices ∀ n, ∀ y, height y = n → K y ≠ 0 → Walk L root y from this _ x rfl k
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y e c
    rcases descent y c with v|⟨a,b,f⟩
    · rw [v]; exact .here
    rw [e] at f
    have p := ih _ f (nextWin y) rfl (by omega)
    have u := Walk.step p (keep (live a) (letter y)) (axis y (via y))
    simpa only [nextWin,put_twice,put_back] using u

theorem connected : Island L K root 0 := by
  have a : F 0 center = 1 := (mainFlags 0).1
  have z : serves L 0 root := keep (live a) none
  have fix (x : Window 5) (e : K x ≠ 0) := (fixed_outside z (reach x e)).1
  exact ⟨fun x => (binary x).1,closed,inK a none,star a,z,reach,fix,
    size_bound _ _ _ (fun x => (binary x).1) fix⟩

theorem massSum : subtotal K (count L) = 320 := by
  have h (x : Window 5) : K x * count L x = K x * N x := by
    by_cases k : K x = 0
    · rw [k,Nat.zero_mul,Nat.zero_mul]
    rw [mass x k]
  unfold subtotal
  rw [funext h]
  exact totals.2

theorem cheap : subtotal K (Refine.single L) = 0 ∧ subtotal K (surplusMark L) = 0 := by
  have b (x : Window 5) : K x * Refine.single L x = 0 ∧ K x * surplusMark L x = 0 := by
    by_cases k : K x = 0
    · simp [k]
    have := (binary x).2 k
    simp only [Refine.single,surplusMark,mass x k,degreeAt]
    split <;> simp_all <;> omega
  have u := funext (fun x => (b x).1)
  have v := funext (fun x => (b x).2)
  simp only [subtotal,u,v,census_const,Nat.zero_mul,and_self]

end Ternary.Active.Refine.Foot.Offset.HubEx
