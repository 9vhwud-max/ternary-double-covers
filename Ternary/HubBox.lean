import Ternary.FrontWitness
import Ternary.CrossRebate

/-! A reciprocal incidence across two directions of a hub forces
a genuine heavy corner, via two distinct completing occurrences. -/

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
  {b c e f : Box d}

def Step (L : List (Box d)) (i : Fin d) (x : Window d) :=
  serves L i x ∧ count L (put x i none) = 0

theorem step_gold (p : Gold L i x) : Step L i x := by
  obtain ⟨u,h⟩ := p.2
  have e := h.2.1
  rw [axis_put_self] at e
  exact ⟨active p.1.1, e ▸ h.1.2.1⟩

def Centre (L : List (Box d)) (x : Window d) (b c : Box d) :=
  count L x = 2 ∧ b ∈ atPoint L x ∧ c ∈ atPoint L x ∧ b ≠ c

theorem centre (cov : Double L) (h : Hub L x) :
    ∃ b c, Centre L x b c := by
  obtain ⟨b,c,q⟩ := two h.1
  obtain ⟨i,r⟩ : ∃ i, Gold L i x := by
    apply Classical.byContradiction; intro n
    have no (i) : ¬Gold L i x := fun p => n ⟨i,p⟩
    have := h.2.2.1
    simp [rich,no,sumI_zero] at this
  have e := Carrier.split cov q (step_gold r).1
  exact ⟨b,c,h.1,by simp [q],by simp [q],fun t => e (by rw [t])⟩

theorem Centre.swap (p : Centre L x b c) : Centre L x c b :=
  ⟨p.1,p.2.2.1,p.2.1,p.2.2.2.symm⟩

private theorem distinct (p : Centre L x b c) (m : e ∈ atPoint L x)
    (u : e ≠ b) (v : e ≠ c) : False := by
  obtain ⟨r,t,q⟩ := two p.1
  unfold Centre at p
  simp only [q,List.mem_cons,List.not_mem_nil,or_false] at p m
  grind

theorem Centre.sides (cov : Double L) (p : Centre L x b c) (s : Step L i x) :
    isPair (axis b i) = 1 ∧ isPair (axis c i) = 1 ∧ axis b i ≠ axis c i := by
  obtain ⟨r,t,q⟩ := two p.1
  have h := Carrier.complete cov q s.1 s.2
  have eq := Carrier.split cov q s.1
  unfold Centre at p
  simp only [q,List.mem_cons,List.not_mem_nil,or_false] at p
  have := h.1; have := h.2.1
  grind

theorem at_side (m : b ∈ atPoint L x) (i : Fin d) :
    edge (axis b i) (axis x i) = 1 := by
  obtain ⟨u,e⟩ := Carrier.marked.mp m
  have q := carried (i:=i) (x:=x) (u:=axis x i) u (by rw [put_back,e])
  have h := in_line (List.mem_filter.mp q).2 (axis x i)
  rw [put_back,e] at h
  exact h.symm

private theorem unique (s t u : Side) (v : Cut)
    (a : isPair s = 1) (p : isPair t = 1) (q : isPair u = 1)
    (m : edge s v = 1) (n : edge t v = 1) (r : edge u v = 1)
    (ne : s ≠ t) (nt : s ≠ u) : t = u := by
  cases s <;> cases t <;> cases u <;> try contradiction
  rename_i l k j; cases v
  · revert l k j; decide +kernel
  · rename_i g; revert l k j g; decide +kernel

def Third (L : List (Box d)) (x : Window d) (b c : Box d) (i : Fin d) (e : Box d) :=
  e ≠ b ∧ e ≠ c ∧ e ∈ atPoint L (flip b x i) ∧ e ∈ atPoint L (flip c x i)

theorem completion (cov : Double L) (p : Centre L x b c) (s : Step L i x) :
    ∃ e, Third L x b c i e := by
  have h : Free.bit L x i ≠ 0 := by simp [Free.bit,s.1.1.1,s.2,p.1]
  exact Free.Cross.common_third cov p.2.1 p.2.2.1 h

private theorem match_side (m : e ∈ atPoint L x) (t : axis e i = axis b i) :
    e ∈ atPoint L (flip b x i) := by
  have q := Free.Cross.move m i
  unfold Chart.flip at *
  rw [t] at q
  exact q

theorem apart (p : Centre L x b c) (u : Third L x b c i e)
    (v : Third L x b c j f) (ij : i ≠ j) : e ≠ f := by
  intro eq; subst f
  obtain ⟨m,h⟩ := Carrier.marked.mp u.2.2.1
  have a := at_side v.2.2.1 i
  unfold Chart.flip at a h
  rw [axis_put_other _ _ _ _ ij.symm] at a
  have n := in_line (List.mem_filter.mp (carried m h)).2 (axis x i)
  rw [put_back,a] at n
  exact distinct p (Carrier.marked.mpr ⟨m,n⟩) u.1 u.2.1

theorem forced (cov : Double L) (p : Centre L x b c) (r : OnWeak L i x)
    (s : Step L j x) (u : Third L x b c i e) (ij : i ≠ j)
    (h : Step L j (flip b x i)) : axis e j = axis c j := by
  have m := Free.Cross.move p.2.1 i
  have pos : count L (flip b x i) ≠ 0 := by
    rw [←point_size]
    intro z; rw [List.length_eq_zero_iff.mp z] at m; contradiction
  have weak : OnWeak L i (flip b x i) := (fixed _ _ _ _).mpr r
  have point : Centre L (flip b x i) b e :=
    ⟨positive cov weak pos,m,u.2.2.1,u.1.symm⟩
  obtain ⟨pb,pe,ne⟩ := point.sides cov h
  obtain ⟨_,pc,nc⟩ := p.sides cov s
  have he := at_side u.2.2.1 j
  unfold Chart.flip at he
  rw [axis_put_other _ _ _ _ ij] at he
  exact unique _ _ _ _ pb pe pc (at_side p.2.1 j) he (at_side p.2.2.1 j) ne nc

theorem heavy (cov : Double L) (p : Centre L x b c) (u : Third L x b c i e)
    (v : Third L x b c j f) (ij : i ≠ j)
    (a : axis e j = axis c j) (g : axis f i = axis c i) :
    4 ≤ count L (flip c (flip c x i) j) := by
  have m := Free.Cross.move (Free.Cross.move p.2.2.1 i) j
  have n := match_side u.2.2.2 a
  have t := match_side v.2.2.2 g
  rw [flip_comm c x j i] at t
  have pos : count L (flip c (flip c x i) j) ≠ 0 := by
    rw [←point_size]; intro z; rw [List.length_eq_zero_iff.mp z] at m; contradiction
  have par : count L (flip c (flip c x i) j) % 4 + 2*carry L (flip c (flip c x i) j) = 2 :=
    carry_formula cov _
  have nz : count L (flip c (flip c x i) j) ≠ 2 :=
    fun z => distinct (b:=e) (c:=c) ⟨z,n,m,u.2.1⟩ t (apart p u v ij).symm v.2.1
  omega

theorem reciprocal (cov : Double L) (p : Centre L x b c)
    (u : OnWeak L i x) (v : OnWeak L j x)
    (s : Step L i x) (t : Step L j x) (ij : i ≠ j)
    (a : Step L j (flip b x i)) (g : Step L i (flip b x j)) :
    4 ≤ count L (flip c (flip c x i) j) := by
  obtain ⟨e,m⟩ := completion cov p s
  obtain ⟨f,n⟩ := completion cov p t
  exact heavy cov p m n ij (forced cov p u t m ij a) (forced cov p v s n ij.symm g)

theorem crossing (cov : Double L) (p : Centre L x b c)
    (r : Gold L i x) (q : Gold L j x) (ij : i ≠ j)
    (a : Step L j (flip b x i)) (g : Step L i (flip b x j)) :
    4 ≤ count L (flip c (flip c x i) j) :=
  reciprocal cov p r.1.1 q.1.1 (step_gold r) (step_gold q) ij a g

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
