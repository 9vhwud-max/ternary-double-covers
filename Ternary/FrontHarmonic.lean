import Ternary.FrontBalance

namespace Ternary.Active.Refine.Foot.Offset.Front
open Chart Lower Corner Cascade RG SupportCode OuterPay
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}

noncomputable def share (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if OnWeak L i x then pay L i x else 0

noncomputable def load (L : List (Box d)) (x : Window d) :=
  sumI (fun i => share L i x)

noncomputable def near (L : List (Box d)) (x : Window d) :=
  if ∃ i, OnWeak L i x then 1 else 0

theorem bound (w : Five L) (x : Window d) :
    load L x ≤ 60 * near L x ∧ near L x ≤ weakSet L x := by
  have t : load L x ≤ sumI (fun i => pay L i x) := by
    apply sumI_mono; intro i;unfold share; split <;> omega
  have := pooled w x
  unfold near;split
  · rename_i r
    obtain ⟨i,u,h⟩ := r
    have g : Walk L (put x i u) x := by
      simpa only [put_twice,put_back] using
        (Walk.step (Walk.here (p:=put x i u)) h.1 (axis x i))
    have := OuterPay.witness.mpr ⟨i,_,h,g⟩
    omega
  rename_i n
  have f (i) : ¬OnWeak L i x := fun p => n ⟨i,p⟩
  simp [load,share,f,sumI_zero]

def ask840 (t : Nat) := 11 * (14 * (60/t))

noncomputable def pay840 (L : List (Box d)) : Schedule d :=
  fun i x t => 11 * harm t + if OnWeak L i x then 24*(60/t) else 0

noncomputable def rebate (L : List (Box d)) : Return d :=
  fun i x => 24 * share L i x

theorem line840 (h : Double L) (w : Five L) (s : serves L i x) (z : count L x = 0) :
    allAt i (draw L ask840 i) x ≤ allAt i (give L (pay840 L) 660 (rebate L) i) x := by
  apply charge h s z
  · intro u; funext n; simp only [pay840,fixed]
  obtain ⟨p,q,v,g,l,a,b,u,c,_,even,weak,_,_,r⟩ := data h w s z
  rw [r]
  have j := Refine.price (Refine.weight w s)
  have t1 := floor p l (by omega)
  have t2 := floor q (by omega) (by omega)
  have t3 := floor v (by omega) u
  unfold pay840 ask840
  by_cases one : crowd L x = 1
  · rw [one]
    obtain ⟨_,min,plain,_,cap,_⟩ := (table l a b u).2 (c one)
    by_cases n : g = 0
    case neg => omega
    by_cases k : OnWeak L i x
    · simp only [rebate,share,k,ite_true,(Refine.weight w s).1,one]
      omega
    have := (plain (Nat.le_of_not_lt (fun p => k (weak one n p)))).2
    omega
  have t : 60/crowd L x ≤ 30 := by
    have := (Refine.weight w s).1;omega
  omega

theorem out840 (m : count L x ≠ 0) :
    sumI (fun i => give L (pay840 L) 660 (rebate L) i x) =
      11 * harm (crowd L x) * crowd L x + 24*load L x +
      660 * surplusMark L x * crowd L x := by
  rw [issue _ _ _ m]
  have f (i) : pay840 L i x (crowd L x) * vote L x i =
      11 * harm (crowd L x) * vote L x i + 24 * share L i x := by
    by_cases e : OnWeak L i x <;>
      simp only [pay840,share,e,ite_true,ite_false,Nat.add_mul,pay,Nat.mul_assoc,
        Nat.mul_zero,Nat.add_zero]
  rw [funext f]
  simp only [sumI_add,sumI_mul,load,crowd]

end Ternary.Active.Refine.Foot.Offset.Front
