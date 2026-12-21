import Ternary.FrontWitness

/-! Single positive windows in islands with less than twenty unused units. -/
namespace Ternary.Active.Refine.Foot.Offset.HubTight
open Chart Lower Corner Cascade Toll Toll.Contact RG Front
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}


def baseFee (t : Nat) :=
  if t=2 then 60 else if t=3 then 40 else if t=5 then 22 else 30

noncomputable def axisFee (L : List (Box d)) (j : Fin d) : Schedule d := fun i x t =>
  if i=j ∧ (10 ≤ spare L (put x i none) ∨ t=5) then 30 else baseFee t

noncomputable def extra (L : List (Box d)) (j : Fin d) : Return d :=
  fun i x => if spare L x < 10 then 10 - spare L x else if i=j then 20 else 44

private theorem table : ∀ a b c : Fin 5,
    let p := a.val+1
    let q := b.val+1
    let v := c.val+1
    let s := 60/p + 60/q + 60/v
    50 ≤ s → s < 60 → 50+s ≤ baseFee p + baseFee q + baseFee v := by
  decide +kernel

theorem line (h : Double L) (w : Five L) (j : Fin d) (u : serves L i x)
    (z : count L x = 0) :
    allAt i (draw L (fun _ => 110) i) x ≤
      allAt i (give L (axisFee L j) 0 (extra L j) i) x := by
  apply charge h u z
  · intro a; funext t; simp only [axisFee,put_twice]
  unfold extra
  by_cases lo : spare L x < 10
  · obtain ⟨p,a⟩ := pure_of_small z u lo
    have t := pure_receipts w p
    have c (v : Fin 3) := (Refine.weight w (keep u (some v))).2
    have row := table ⟨crowd L (put x i (some 0))-1,by have := c 0; omega⟩
      ⟨crowd L (put x i (some 1))-1,by have := c 1; omega⟩
      ⟨crowd L (put x i (some 2))-1,by have := c 2; omega⟩
    simp only [Nat.sub_add_cancel (c 0).1,Nat.sub_add_cancel (c 1).1,Nat.sub_add_cancel (c 2).1] at row
    simp only [sum3,(Refine.weight w (keep u _)).1] at t
    have f (n : Nat) : baseFee n ≤ axisFee L j i x n := by
      unfold axisFee; split
      · rename_i r; rw [←p.2.1,put_back] at r; rw [show n=5 by omega]; decide
      exact Nat.le_refl _
    have g (v : Fin 3) : count L (put x i (some v)) = 2 := pos_of_pure p v
    simp only [allAt,sum4,sum3,←p.2.1,put_back,z,g,lo,ite_true,reduceCtorEq,ite_false,
      Nat.zero_mul,Nat.add_zero]
    have := f (crowd L (put x i (some 0))); have := f (crowd L (put x i (some 1)))
    have := f (crowd L (put x i (some 2)))
    omega
  obtain ⟨p,q,v,g,_,_,_,_,_,_,_,_,_,_,r⟩ := data h w u z
  rw [r]
  have f (t : Nat) : 22 ≤ axisFee L j i x t ∧ (i=j → 30 ≤ axisFee L j i x t) := by
    unfold axisFee baseFee; (repeat' split) <;> omega
  have := f p; have := f q; have := f v
  rw [ite_eq_right lo]; split <;> omega

end Ternary.Active.Refine.Foot.Offset.HubTight
