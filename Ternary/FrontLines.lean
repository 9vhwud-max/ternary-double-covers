import Ternary.FrontSetup

namespace Ternary.Active.Refine.Foot.Offset.Front
open Chart Lower Corner Cascade RG SupportCode OuterPay
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}

abbrev Schedule (d : Nat) := Fin d → Window d → Nat → Nat
abbrev Return (d : Nat) := Fin d → Window d → Nat

noncomputable def draw (L : List (Box d)) (a : Nat → Nat) (i : Fin d) (x : Window d) :=
  if count L x = 0 then a (crowd L x) * vote L x i else 0

noncomputable def give (L : List (Box d)) (f : Schedule d) (k : Nat) (e : Return d)
    (i : Fin d) (x : Window d) :=
  (if count L x = 0 then e i x else f i x (crowd L x) + k * surplusMark L x) * vote L x i

theorem charge (h : Double L) (s : serves L i x) (z : count L x = 0)
    (a : Nat → Nat) (f : Schedule d) (k : Nat) (e : Return d)
    (fix : ∀ u, f i (put x i u) = f i x)
    (bound : a (crowd L x) ≤
      allAt i (fun y => if count L y = 0 then e i x else f i x (crowd L y) + k*surplusMark L y) x) :
    allAt i (draw L a i) x ≤ allAt i (give L f k e i) x := by
  obtain ⟨p,q,v,_,_,t⟩ := arrange (fun _ => 0) (axis x i)
  have u := odd_unique h i x s.1.1
  rw [allAt,←t,put_back,show emptyAt L x = 1 by simp [emptyAt,z]] at u
  have pos (r) (g : emptyAt L (put x i r) = 0) : count L (put x i r) ≠ 0 := by
    unfold emptyAt at g; split at g <;> omega
  have up := pos p (by omega); have uq := pos q (by omega); have uv := pos v (by omega)
  simp only [allAt,←t,put_back] at bound ⊢
  simp only [draw,give,z,up,uq,uv,vote,fix,s,keep s,ite_true,ite_false,Nat.mul_one,
    Nat.add_zero] at bound ⊢
  exact bound

theorem pool (L : List (Box d)) (a : Nat → Nat) (f : Schedule d) (k : Nat) (e : Return d)
    (line : ∀ i x, serves L i x → count L x = 0 →
        allAt i (draw L a i) x ≤ allAt i (give L f k e i) x) :
    census 1 1 (fun x => sumI fun i => draw L a i x) ≤
      census 1 1 (fun x => sumI fun i => give L f k e i x) := by
  have each (i : Fin d) (x : Window d) :
      allAt i (draw L a i) x ≤ allAt i (give L f k e i) x := by
    by_cases s : serves L i x
    · obtain ⟨u,r⟩ := s.2
      simpa only [allAt,put_twice] using line i _ (keep s u) r
    have n (u) : ¬serves L i (put x i u) := fun t =>
      s (by simpa only [put_twice,put_back] using keep t (axis x i))
    simp [draw,allAt,sum4,sum3,vote,n]
  have part (i) : census 1 1 (draw L a i) ≤ census 1 1 (give L f k e i) := by
    have := census_mono 1 1 (each i)
    rw [average,average] at this;omega
  rw [census_sumI 1 1 (draw L a),census_sumI 1 1 (give L f k e)]
  exact sumI_mono part

theorem take (a : Nat → Nat) (z : count L x = 0) :
    sumI (fun i => draw L a i x) = a (crowd L x) * crowd L x := by
  simp only [draw,z,ite_true,sumI_mul,crowd]

theorem issue (f : Schedule d) (e : Return d) (k : Nat) (m : count L x ≠ 0) :
    sumI (fun i => give L f k e i x) =
      sumI (fun i => f i x (crowd L x) * vote L x i) +
        k * surplusMark L x * crowd L x := by
  simp only [give,m,ite_false,Nat.add_mul,sumI_add,sumI_mul,crowd]

end Ternary.Active.Refine.Foot.Offset.Front
