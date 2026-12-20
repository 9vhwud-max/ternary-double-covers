import Ternary.SoloLine
namespace Ternary.Active.Refine.Foot.Offset.SoloLine
open Chart Lower Corner
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Prop} {r : Nat}
  {i j k : Fin d} {x : Window d} {a b c : Fin 3}

structure Step (L : List (Box d)) (K : Window d → Prop) (r : Nat) (x : Window d)
    (i : Fin d) (a b c : Fin 3) : Prop where
  here : V L K r x i = 1
  high : sumI (V L K r x) = 4
  ax : axis x i = some a
  tr : Triple a b c
  low : sumI (V L K r (line x i b)) = 3
  next : sumI (V L K r (line x i c)) = 4

theorem delta (i : Fin d) : sumI (D i) = 1 := sumI_delta i

theorem bound (x : Window d) (i : Fin d) : V L K r x i ≤ R L r i := by
  by_cases e : rank L i = r
  · rw [R,ite_eq_left e]; exact cap _ _
  simp [V,R,e]

namespace Board
variable (f : Board L K)
include f

theorem slots (e : rank L i = r) : sumI (R L r) ≤ 5 := by
  refine Nat.le_trans ?_ (f.w i)
  apply sumI_mono; intro j
  unfold R
  split
  · rename_i z; simp [component,same_component (e.trans z.symm)]
  exact Nat.zero_le _

theorem pick (s : V L K r x i = 1) (g : sumI (V L K r x) = 4) :
    ∃ a b c, Step L K r x i a b c := by
  obtain ⟨b,c,e,t,m,n,p⟩ := f.letters s
  have o := f.ordinary s g (veq.mp s).2.1
  cases z : axis x i with
  | none => contradiction
  | some v =>
    rcases (show v=b ∨ v=c ∨ v=e by unfold Triple at t; omega) with rfl|rfl|rfl
    · unfold line at m; rw [←z,put_back] at m; omega
    · exact ⟨_,_,_,s,g,z,⟨Ne.symm t.1,t.2.2,t.2.1⟩,m,p⟩
    exact ⟨_,_,_,s,g,z,⟨Ne.symm t.2.1,Ne.symm t.2.2,t.1⟩,m,n⟩

theorem two (u : Step L K r x i a b c) (ne : i ≠ k) (q : rank L k = r) :
    V L K r x k + V L K r (line x i b) k + V L K r (line x i c) k = 2 := by
  have h := f.fan u.here ne q u.tr
  unfold line at h; rw [←u.ax,put_back] at h; exact h

theorem partner (u : Step L K r x i a b c) :
    ∃ j, i ≠ j ∧ V L K r x j = 1 ∧ V L K r (line x i b) j = 1 := by
  have s := u.here
  have g := f.own s b
  have p := u.high; have q := u.low
  rw [unmask s] at p; rw [unmask g] at q
  obtain ⟨j,ij,v,t⟩ := pairfill f.w p q (veq.mp s).2.2 (veq.mp g).2.2
  rw [unmask s,unmask g]
  exact ⟨j,ij,ite_eq_left v,ite_eq_left t⟩

theorem formula (u : Step L K r x i a b c)
    (ij : i ≠ j) (j0 : V L K r x j = 1) (j1 : V L K r (line x i b) j = 1)
    (k : Fin d) :
    V L K r x k + V L K r (line x i b) k = R L r k + D i k + D j k ∧
    V L K r (line x i c) k + D j k = R L r k := by
  have p (v) : R L r v + D i v + D j v ≤ V L K r x v + V L K r (line x i b) v := by
    by_cases vi : v=i
    · subst v; simp [D,R,(veq.mp u.here).2.1,ij,u.here,f.own u.here b]
    by_cases vj : v=j
    · subst v; simp [D,R,(veq.mp j0).2.1,vi,j0,j1]
    simp only [D,vi,vj,ite_false,Nat.add_zero]
    unfold R; split
    · rename_i e; have := f.two u (Ne.symm vi) e
      have := cap (L:=L) (K:=K) (r:=r) (line x i c) v; omega
    exact Nat.zero_le _
  have eq : V L K r x k + V L K r (line x i b) k = R L r k + D i k + D j k := by
    refine Nat.le_antisymm ?_ (p k)
    apply Nat.le_of_not_lt; intro bad
    have strict (v) : R L r v + D i v + D j v + D k v ≤ V L K r x v + V L K r (line x i b) v := by
      by_cases vk : v=k
      · subst v; rw [show D k k = 1 by simp [D]]; exact bad
      rw [show D k v = 0 by simp [D,vk],Nat.add_zero]; exact p _
    have z := sumI_mono strict
    simp only [sumI_add,delta,u.high,u.low] at z
    have lower (v) : V L K r x v + V L K r (line x i c) v + V L K r (line x i b) v ≤
        2 * R L r v + D i v := by
      by_cases h : rank L v = r
      · rw [R,ite_eq_left h]
        by_cases g : v=i
        · subst v; simp [D,u.here,f.own u.here b,f.own u.here c]
        have := f.two u (Ne.symm g) h; omega
      simp [V,h]
    have l := sumI_mono lower
    simp only [sumI_add,delta,sumI_mul,u.high,u.low,u.next] at l; omega
  refine ⟨eq,?_⟩
  by_cases ki : k=i
  · subst k; simp [f.own u.here c,R,(veq.mp u.here).2.1,D,ij]
  by_cases q : rank L k = r
  · have := f.two u (Ne.symm ki) q
    rw [R,ite_eq_left q,show D i k = 0 by simp [D,ki]] at eq
    rw [R,ite_eq_left q]; omega
  have kj : k ≠ j := fun e => q (e.symm ▸ (veq.mp j0).2.1)
  simp [V,q,D,R,kj]

end Board
end Ternary.Active.Refine.Foot.Offset.SoloLine
