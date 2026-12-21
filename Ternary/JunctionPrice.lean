import Ternary.FrontWitness

namespace Ternary.Active.Refine.Foot.Offset.Front.Junction
open Chart Lower Corner Cascade RG SupportCode OuterPay
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
  {K : Window d → Nat}

/-- Among gold lines, the 245 pattern has a choice of which endpoint
pays its last three units.  Detect it without choosing a hole. -/
noncomputable def steps (L : List (Box d)) (x : Window d) :=
  if count L x = 0 then 0 else step (crowd L x)

def Bridge (L : List (Box d)) (i : Fin d) (x : Window d) :=
  Gold L i x ∧ allAt i (quoteAt L) x = 28 ∧ allAt i (steps L) x = 5

def Linked (L : List (Box d)) (i : Fin d) (x : Window d) :=
  ∃ u, Hub L (put x i u) ∧ crowd L (put x i u) = 4

theorem sameLine (L : List (Box d)) (i : Fin d) (x : Window d) (u : Cut) :
    Bridge L i (put x i u) ↔ Bridge L i x := by
  simp [Bridge,gold_fixed,allAt,put_twice]

theorem sameLink (L : List (Box d)) (i : Fin d) (x : Window d) (u : Cut) :
    Linked L i (put x i u) ↔ Linked L i x := by
  simp [Linked,put_twice]

def cut (e : Bool) (t : Nat) :=
  if e then (if t=4 ∨ t=5 then 3 else 0) else if t=5 then 6 else 0

noncomputable def discount (L : List (Box d)) (i : Fin d) (x : Window d) (t : Nat) :=
  if Bridge L i x then cut (decide (Linked L i x)) t else 0

noncomputable def net (L : List (Box d)) : Schedule d :=
  fun i x t => pay36 L i x t - discount L i x t

theorem stable (L : List (Box d)) (i : Fin d) (x : Window d) (u : Cut) :
    net L i (put x i u) = net L i x := by
  funext t
  simp [net,discount,sameLine,sameLink,pay36,red_fixed,gold_fixed]

theorem splitFee (L : List (Box d)) (i : Fin d) (x : Window d) (t : Nat) :
    net L i x t + discount L i x t = pay36 L i x t := by
  apply Nat.sub_add_cancel
  unfold discount
  split
  · rename_i b
    have p := b.1
    simp only [pay36,p,p.1,ite_true]
    unfold cut rise;split <;> split <;> split <;> (try split) <;> omega
  exact Nat.zero_le _

theorem table245 {p q v : Nat} (l : 1≤p) (a : p≤q) (b : q≤v) (u : v≤5)
    (y : tariff p + tariff q + tariff v = 28)
    (z : step p + step q + step v = 5) : p=2 ∧ q=4 ∧ v=5 := by
  have test : ∀ i j k : Fin 5, i≤j → j≤k →
      tariff (i.val+1) + tariff (j.val+1) + tariff (k.val+1) = 28 →
      step (i.val+1) + step (j.val+1) + step (k.val+1) = 5 →
      i.val+1=2 ∧ j.val+1=4 ∧ k.val+1=5 := by decide +kernel
  have t := test ⟨p-1,by omega⟩ ⟨q-1,by omega⟩ ⟨v-1,by omega⟩
    (by change p-1 ≤ q-1;omega) (by change q-1 ≤ v-1;omega)
  simp only [Nat.sub_add_cancel l,Nat.sub_add_cancel (by omega : 1 ≤ q),
    Nat.sub_add_cancel (by omega : 1 ≤ v)] at t
  exact t y z

theorem net36 (h : Double L) (w : Five L) (s : serves L i x) (z : count L x = 0) :
    allAt i (draw L ask36 i) x ≤ allAt i (give L (net L) 3 (backing L) i) x := by
  by_cases sw : Bridge L i x
  · apply charge h s z _ _ _ _ (stable L i x)
    obtain ⟨p,q,v,g,l,a,b,u,_,_,_,_,_,t,r⟩ := data h w s z
    have y := r step 0 0
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] at y
    change allAt i (steps L) x = _ at y
    obtain ⟨rfl,rfl,rfl⟩ := table245 l a b u (t.symm.trans sw.2.1) (y.symm.trans sw.2.2)
    rw [r]
    have m : net L i x 2 + net L i x 4 + net L i x 5 = 36 := by
      simp only [net,pay36,discount,sw,sw.1,sw.1.1,ite_true]
      cases decide (Linked L i x) <;> rfl
    unfold ask36;split <;> (try split) <;> omega
  have e : allAt i (give L (net L) 3 (backing L) i) x =
      allAt i (give L (pay36 L) 3 (backing L) i) x := by
    simp [give,allAt,sum4,sum3,net,discount,sameLine,sw]
  rw [e]; exact line36 h w s z

end Ternary.Active.Refine.Foot.Offset.Front.Junction
