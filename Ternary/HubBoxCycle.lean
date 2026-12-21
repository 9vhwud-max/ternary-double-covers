import Ternary.HubBoxMixed

/-! A directed triangle forces a new actual box with an exact
three-axis rejection set at the hub. -/

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
  {b c e f : Box d}

variable {k : Fin d} {t : Box d}

theorem other (cov : Double L) (p : Centre L x b c)
    {y : Window d} (m : b ∈ atPoint L y) : ∃ t ∈ atPoint L y, t ≠ b := by
  apply Classical.byContradiction; intro no
  have f (t) (mt : t ∈ L) :
      oddHit y t + (if t=c then 1 else 0) ≤ oddHit x t := by
    by_cases h : oddHit y t = 1
    · have eq : t=b := Classical.byContradiction fun n =>
        no ⟨t,Carrier.marked.mpr ⟨mt,h⟩,n⟩
      subst t
      rw [h,ite_eq_right p.2.2.2,(Carrier.marked.mp p.2.1).2]; decide
    have z : oddHit y t = 0 := by unfold oddHit at *; omega
    rw [z,Nat.zero_add]
    by_cases t0 : t=c
    · subst t;rw [ite_eq_left rfl,(Carrier.marked.mp p.2.2.1).2]; decide
    rw [ite_eq_right t0]; exact Nat.zero_le _
  have a := total_le L _ _ f
  rw [total_plus] at a
  have pos : 1 ≤ total L (fun t => if t=c then 1 else 0) := by
    obtain ⟨U,V,h⟩ := List.append_of_mem (Carrier.marked.mp p.2.2.1).1
    rw [h]; simp [total];omega
  have z : count L y ≠ 0 := by
    rw [←point_size]; intro q; rw [List.length_eq_zero_iff.mp q] at m; contradiction
  have par : count L y % 4 + 2*carry L y = 2 := carry_formula cov _
  change count L y + _ ≤ count L x at a
  have := p.1;omega

private theorem move (m : e ∈ atPoint L x) (t : axis e i = axis b i) :
    e ∈ atPoint L (flip b x i) := by
  have q := Free.Cross.move m i
  unfold Chart.flip at *
  rw [t] at q
  exact q

theorem double_flip (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (ij : i ≠ j)
    (u : serves L j (flip b x i)) (s : Third L x b c j e) :
    Centre L (flip b (flip b x i) j) b e := by
  have a := opposed cov w p n rb rc qb qc hi hj ij u
  have eq := (carriers cov w p n rb rc hj s hi).2 ij
  have h := move s.2.2.1 (eq.2.mpr a)
  rw [flip_comm b x j i] at h
  have pos : count L (flip b (flip b x i) j) ≠ 0 := by
    rw [←point_size]; intro q;rw [List.length_eq_zero_iff.mp q] at h;contradiction
  have par : count L (flip b (flip b x i) j) % 4 + 2*carry L (flip b (flip b x i) j) = 2 :=
    carry_formula cov _
  have := qb i j hi hj ij
  exact ⟨by omega,Free.Cross.move (Free.Cross.move p.2.1 i) j,h,s.1.symm⟩

private theorem opposite (s t : Side) (u : Cut) (a : isPair s = 1) (b : isPair t = 1)
    (ne : s ≠ t) (p : edge s u = 1) (q : edge t u = 1) :
    edge t (switch s u) = 0 := by
  cases s <;> cases t <;> try contradiction
  rename_i i j; cases u
  · revert i j;decide +kernel
  rename_i k; revert i j k;decide +kernel

private theorem first_reject {y : Window d} (q : Centre L y b e)
    (m : t ∈ atPoint L (flip b y k)) (ne : t ≠ b)
    (no : edge (axis e k) (switch (axis b k) (axis y k)) = 0) :
    edge (axis t k) (axis y k) = 0 := by
  have f := at_side m k
  unfold Chart.flip at f
  rw [axis_put_self] at f
  have nex : t ≠ e := by intro eq;subst t;omega
  obtain ⟨u,h⟩ := Carrier.marked.mp m
  unfold Chart.flip at h
  have a := in_line (List.mem_filter.mp (carried u h)).2 (axis y k)
  rw [put_back] at a
  by_cases hit : oddHit y t = 1
  · have tm := Carrier.marked.mpr ⟨u,hit⟩
    obtain ⟨a,b,d⟩ := two q.1
    have bm := q.2.1;have em := q.2.2.1;have dist := q.2.2.2
    simp only [d,List.mem_cons,List.not_mem_nil,or_false] at tm bm em
    grind
  have g : oddHit y t = 0 := by unfold oddHit at *; omega
  exact a.symm.trans g

theorem reject (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (m : t ∈ atPoint L (flip b (flip b (flip b x i) j) k)) (ne : t ≠ b) :
    edge (axis t k) (axis x k) = 0 := by
  obtain ⟨e,s⟩ := completion cov p (step_gold hj)
  have ct := double_flip cov w p n rb rc qb qc hi hj ij u s
  have eq := forced cov p hj.1.1 (step_gold hk) s jk (rb j hj k v)
  have f := p.sides cov (step_gold hk)
  have miss := opposite _ _ _ f.1 f.2.1 f.2.2 (at_side p.2.1 k) (at_side p.2.2.1 k)
  have axisEq : axis (flip b (flip b x i) j) k = axis x k := by
    unfold Chart.flip
    rw [axis_put_other _ _ _ _ jk,axis_put_other _ _ _ _ ki.symm]
  have no := first_reject ct m ne (by rw [axisEq,eq,miss])
  rwa [axisEq] at no

theorem cycle_box (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (z : serves L i (flip b x k)) :
    ∃ t, t ∈ atPoint L (flip b (flip b (flip b x i) j) k) ∧
      ∀ l, edge (axis t l) (axis x l) = 0 ↔ l = i ∨ l = j ∨ l = k := by
  have m := Free.Cross.move (Free.Cross.move (Free.Cross.move p.2.1 i) j) k
  obtain ⟨t,mt,ne⟩ := other cov p m
  have ak := reject cov w p n rb rc qb qc hi hj hk ij jk ki u v mt ne
  have mt' := mt
  rw [flip_comm b x i j, flip_comm b (flip b x j) i k] at mt'
  have ai := reject cov w p n rb rc qb qc hj hk hi jk ki ij v z mt' ne
  rw [flip_comm b x j k, flip_comm b (flip b x k) j i] at mt'
  have aj := reject cov w p n rb rc qb qc hk hi hj ki ij jk z u mt' ne
  refine ⟨t,mt,fun l => ?_⟩
  constructor
  · intro a
    apply Classical.byContradiction;intro h
    simp only [not_or] at h
    have ht := at_side mt l
    unfold Chart.flip at ht
    rw [axis_put_other _ _ _ _ (Ne.symm h.2.2),axis_put_other _ _ _ _ (Ne.symm h.2.1),
      axis_put_other _ _ _ _ (Ne.symm h.1)] at ht
    omega
  rintro (rfl|rfl|rfl) <;> assumption

theorem fresh (p : Centre L x b c) (ij : i ≠ j)
    (cut : ∀ l, edge (axis t l) (axis x l) = 0 ↔ l = i ∨ l = j ∨ l = k) :
    t ≠ b ∧ t ≠ c ∧ ∀ l e, Third L x b c l e → t ≠ e := by
  have ai := (cut i).mpr (.inl rfl)
  have aj := (cut j).mpr (.inr (.inl rfl))
  refine ⟨?_,?_,?_⟩
  · intro h;subst t;have := at_side p.2.1 i;omega
  · intro h;subst t;have := at_side p.2.2.1 i;omega
  intro l e s h;subst t
  by_cases li : l=i
  · subst l
    have a := at_side s.2.2.1 j
    unfold Chart.flip at a
    rw [axis_put_other _ _ _ _ ij] at a;omega
  have a := at_side s.2.2.1 i
  unfold Chart.flip at a
  rw [axis_put_other _ _ _ _ li] at a;omega

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
