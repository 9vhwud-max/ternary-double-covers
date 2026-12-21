import Ternary.HubBoxCube

/-! The directed triangle assigns one of its five original carriers to
every binary corner. Distinct extra boxes cannot meet at a light one. -/

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y : Window d}
  {b c e f t s : Box d}

def Vertex (x : Window d) (b c : Box d) (i j k : Fin d) (y : Window d) :=
  ∃ r s v : Box d, (r=b ∨ r=c) ∧ (s=b ∨ s=c) ∧ (v=b ∨ v=c) ∧
    y = flip v (flip s (flip r x i) j) k

def Seed (L : List (Box d)) (x : Window d) (b c : Box d) (i j k : Fin d) (e : Box d) :=
  e = b ∨ e = c ∨ ∃ l, (l=i ∨ l=j ∨ l=k) ∧ Third L x b c l e

def Skip (x : Window d) (t : Box d) (i j k : Fin d) :=
  ∀ l, edge (axis t l) (axis x l) = 0 ↔ l = i ∨ l = j ∨ l = k

private theorem turn (m : e ∈ atPoint L x) (t : axis e i = axis b i) :
    e ∈ atPoint L (flip b x i) := by
  have q := Free.Cross.move m i
  unfold Chart.flip at *
  rw [t] at q
  exact q

private theorem exchange (x : Window d) (b c : Box d) (ij : i ≠ j) :
    flip c (flip b x i) j = flip b (flip c x j) i := by
  unfold Chart.flip
  rw [axis_put_other _ _ _ _ ij,axis_put_other _ _ _ _ ij.symm,put_comm _ _ _ _ _ ij]

theorem ringMid (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (a : Third L x b c j e) (r : Box d) (hr : r=b ∨ r=c) :
    e ∈ atPoint L (flip c (flip r (flip b x i) j) k) := by
  have eq := ((carriers cov w p n rb rc hj a hi).2 ij).2.mpr
    (opposed cov w p n rb rc qb qc hi hj ij u)
  have q := forced cov p hj.1.1 (step_gold hk) a jk (rb j hj k v)
  have m : e ∈ atPoint L (flip r x j) := by
    rcases hr with rfl|rfl
    · exact a.2.2.1
    · exact a.2.2.2
  rw [exchange x b r ij]
  exact turn (turn m eq) q

theorem ringSeed (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (z : serves L i (flip b x k))
    (hy : Vertex x b c i j k y) :
    ∃ e, Seed L x b c i j k e ∧ e ∈ atPoint L y := by
  obtain ⟨r,h,t,hr,hh,ht,rfl⟩ := hy
  obtain ⟨ei,si⟩ := completion cov p (step_gold hi)
  obtain ⟨ej,sj⟩ := completion cov p (step_gold hj)
  obtain ⟨ek,sk⟩ := completion cov p (step_gold hk)
  have atJ (a) (ha : a=b ∨ a=c) : ej ∈ atPoint L (flip c (flip a (flip b x i) j) k) :=
    ringMid cov w p n rb rc qb qc hi hj hk ij jk u v sj a ha
  have atK (a) (ha : a=b ∨ a=c) : ek ∈ atPoint L (flip a (flip b (flip c x i) j) k) := by
    rw [exchange x c b ij,exchange _ c a ki.symm]
    exact ringMid cov w p n rb rc qb qc hj hk hi jk ki v z sk a ha
  have atI (a) (ha : a=b ∨ a=c) : ei ∈ atPoint L (flip b (flip c (flip a x i) j) k) := by
    rw [exchange _ c b jk,exchange x a b ki.symm]
    exact ringMid cov w p n rb rc qb qc hk hi hj ki ij z u si a ha
  have ti : Seed L x b c i j k ei := .inr (.inr ⟨_,.inl rfl,si⟩)
  have tj : Seed L x b c i j k ej := .inr (.inr ⟨_,.inr (.inl rfl),sj⟩)
  have tk : Seed L x b c i j k ek := .inr (.inr ⟨_,.inr (.inr rfl),sk⟩)
  rcases hr with rfl|rfl <;> rcases hh with rfl|rfl <;> rcases ht with rfl|rfl
  · exact ⟨_,.inl rfl,Free.Cross.move (Free.Cross.move (Free.Cross.move p.2.1 i) j) k⟩
  · exact ⟨_,tj,atJ _ (.inl rfl)⟩
  · exact ⟨_,ti,atI _ (.inl rfl)⟩
  · exact ⟨_,tj,atJ _ (.inr rfl)⟩
  · exact ⟨_,tk,atK _ (.inl rfl)⟩
  · exact ⟨_,tk,atK _ (.inr rfl)⟩
  · exact ⟨_,ti,atI _ (.inr rfl)⟩
  · exact ⟨_,.inr (.inl rfl),Free.Cross.move (Free.Cross.move (Free.Cross.move p.2.2.1 i) j) k⟩

private theorem notSeed (p : Centre L x b c) (ij : i ≠ j) (a : Skip x t i j k)
    (se : Seed L x b c i j k e) : t ≠ e := by
  have h := fresh p ij a
  rcases se with rfl | rfl | ⟨l,_,m⟩
  · exact h.1
  · exact h.2.1
  · exact h.2.2 l e m

private theorem twoOrMore (cov : Double L) (mt : t ∈ atPoint L y) :
    count L y = 2 ∨ 4 ≤ count L y := by
  have pos : count L y ≠ 0 := by
    rw [←point_size];intro h;rw [List.length_eq_zero_iff.mp h] at mt;contradiction
  have par : count L y % 4 + 2*carry L y = 2 := carry_formula cov _
  omega

private theorem three (cov : Double L) (mt : t ∈ atPoint L y) (me : e ∈ atPoint L y)
    (ne : t ≠ e) (ms : s ∈ atPoint L y) (st : s ≠ t) (se : s ≠ e) : 4 ≤ count L y := by
  rcases twoOrMore cov mt with h|h
  · obtain ⟨r,q,a⟩ := two h
    simp only [a,List.mem_cons,List.not_mem_nil,or_false] at mt me ms
    grind
  exact h

theorem eight (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (z : serves L i (flip b x k))
    (a : Skip x t i j k) (cube : Cube L x b c t i j k) (hy : Vertex x b c i j k y) :
    ∃ e, Seed L x b c i j k e ∧ e ∈ atPoint L y ∧ t ∈ atPoint L y ∧ t ≠ e ∧
      (∀ f ∈ atPoint L y, f ≠ t → f ≠ e → 4 ≤ count L y) := by
  obtain ⟨e,se,me⟩ := ringSeed cov w p n rb rc qb qc hi hj hk ij jk ki u v z hy
  obtain ⟨r,h,s,hr,hh,hs,rfl⟩ := hy
  have mt := cube r h s hr hh hs
  have ne := notSeed p ij a se
  exact ⟨e,se,me,mt,ne,fun _ => three cov mt me ne⟩

theorem ringHit (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (z : serves L i (flip b x k))
    (a : Skip x t i j k) (h : Skip x s i j k) (ne : t ≠ s)
    (hy : Vertex x b c i j k y) (mt : t ∈ atPoint L y) (ms : s ∈ atPoint L y) :
    4 ≤ count L y := by
  obtain ⟨e,se,me⟩ := ringSeed cov w p n rb rc qb qc hi hj hk ij jk ki u v z hy
  exact three cov mt me (notSeed p ij a se) ms ne.symm (notSeed p ij h se)

private theorem ends (s t : Side) (u v : Cut) (ne : u ≠ v)
    (su : edge s u = 1) (sv : edge s v = 1)
    (tu : edge t u = 1) (tv : edge t v = 1) : s = t := by
  cases u <;> cases v <;> try contradiction
  all_goals cases s <;> cases t <;> decide +revert +kernel

private theorem apartMoves (s t : Side) (u : Cut) (p : isPair s = 1) (q : isPair t = 1)
    (ne : s ≠ t) (hs : edge s u = 1) (ht : edge t u = 1) :
    switch s u ≠ switch t u := by
  cases s <;> cases t <;> try contradiction
  cases u <;> decide +revert +kernel

/-- If the same extra box marks the two corners of the middle edge,
both corners are heavy or the common direction is not productive. -/
theorem ringLock (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (a : Skip x t i j k) (m : t ∈ atPoint L (flip c (flip b (flip b x i) j) k))
    (m' : t ∈ atPoint L (flip c (flip c (flip b x i) j) k)) (r : Box d) (hr : r=b ∨ r=c) :
    let y := flip c (flip r (flip b x i) j) k
    serves L j y → 4 ≤ count L y := by
  intro y hy
  obtain ⟨e,he⟩ := completion cov p (step_gold hj)
  have te := (fresh p ij a).2.2 j e he
  have me : e ∈ atPoint L y := ringMid cov w p n rb rc qb qc hi hj hk ij jk u v he r hr
  have mt : t ∈ atPoint L y := by
    unfold y;rcases hr with rfl|rfl <;> assumption
  obtain ⟨pb,pc,ne⟩ := p.sides cov (step_gold hj)
  have neq := apartMoves _ _ _ pb pc ne (at_side p.2.1 j) (at_side p.2.2.1 j)
  have eq : axis t j = axis e j := by
    have mb := at_side m j
    have mc := at_side m' j
    have eb := at_side he.2.2.1 j
    have ec := at_side he.2.2.2 j
    unfold Chart.flip at mb mc eb ec
    rw [axis_put_other _ _ _ _ jk.symm,axis_put_self,axis_put_other _ _ _ _ ij] at mb mc
    rw [axis_put_self] at eb ec
    exact ends _ _ _ _ neq mb mc eb ec
  rcases twoOrMore cov mt with h|h
  · obtain ⟨r,q,row⟩ := two h
    have sp := Carrier.split cov row hy
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at mt me
    grind
  exact h

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
