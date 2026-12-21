import Ternary.RingCorners

/-! Two extras with disjoint singleton sets meet in the binary cube.
The alternative forces opposite nonproductive lines with positive stars. -/

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y : Window d}
  {b c e f t s : Box d}

theorem ringTurn (m : t ∈ atPoint L x) (o : Cut) (i : Fin d)
    (q : edge (axis t i) o = 1) : t ∈ atPoint L (put x i o) := by
  obtain ⟨u,h⟩ := Carrier.marked.mp m
  have v := carried (i:=i) (x:=x) (u:=axis x i) u (by rw [put_back,h])
  exact Carrier.marked.mpr ⟨u,(in_line (List.mem_filter.mp v).2 o).trans q⟩

theorem ringMark (m : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (l : Fin d) (hl : l=i ∨ l=j ∨ l=k) :
    edge (axis t l) (switch (axis b l) (axis x l)) = 1 := by
  have h := at_side m l
  unfold Chart.flip at h
  rcases hl with rfl|rfl|rfl
  · rwa [axis_put_other _ _ _ _ ki,axis_put_other _ _ _ _ ij.symm,axis_put_self] at h
  · rwa [axis_put_other _ _ _ _ jk.symm,axis_put_self,axis_put_other _ _ _ _ ij] at h
  · rwa [axis_put_self,axis_put_other _ _ _ _ jk,axis_put_other _ _ _ _ ki.symm] at h

private theorem brick {r u v : Box d}
    (m : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : edge (axis t i) (switch (axis r i) (axis x i)) = 1)
    (h : edge (axis t j) (switch (axis u j) (axis x j)) = 1)
    (g : edge (axis t k) (switch (axis v k) (axis x k)) = 1) :
    t ∈ atPoint L (flip v (flip u (flip r x i) j) k) := by
  have m' := ringTurn (ringTurn (ringTurn m _ i a) _ j h) _ k g
  unfold Chart.flip at m' ⊢
  rw [put_comm _ k i _ _ ki,put_comm _ k j _ _ jk.symm,put_twice,
    put_comm _ j i _ _ ij.symm,put_twice,put_twice] at m'
  rw [axis_put_other _ j k _ jk,axis_put_other _ i k _ ki.symm,axis_put_other _ i j _ ij]
  exact m'

private theorem freeSide (s t : Side) (u : Cut) (p : isPair s = 1)
    (hs : edge s u = 1) (q : isPair t ≠ 0) (ht : edge t u = 0) :
    edge t (switch s u) = 1 := by
  cases s <;> cases t <;> try contradiction
  cases u <;> decide +revert +kernel

def Pin (t s : Box d) (l : Fin d) :=
  isPair (axis t l) = 0 ∧ isPair (axis s l) = 0

theorem ringMeet (cov : Double L) (p : Centre L x b c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : Skip x t i j k) (h : Skip x s i j k)
    (mt : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (ms : s ∈ atPoint L (flip c (flip c (flip c x i) j) k))
    (no : ∀ l, l=i ∨ l=j ∨ l=k → ¬ Pin t s l) :
    ∃ y, Vertex x b c i j k y ∧ t ∈ atPoint L y ∧ s ∈ atPoint L y := by
  have pick (l) (hl : l=i ∨ l=j ∨ l=k) :
      ∃ r : Box d, (r=b ∨ r=c) ∧
        edge (axis t l) (switch (axis r l) (axis x l)) = 1 ∧
        edge (axis s l) (switch (axis r l) (axis x l)) = 1 := by
    have gold : Gold L l x := by rcases hl with rfl|rfl|rfl <;> assumption
    obtain ⟨pb,pc,_⟩ := p.sides cov (step_gold gold)
    by_cases g : isPair (axis s l) = 0
    · have f : isPair (axis t l) ≠ 0 := fun z => no _ hl ⟨z,g⟩
      exact ⟨c,.inr rfl,freeSide _ _ _ pc (at_side p.2.2.1 l) f ((a l).mpr hl),
        ringMark ms ij jk ki l hl⟩
    exact ⟨b,.inl rfl,ringMark mt ij jk ki l hl,
      freeSide _ _ _ pb (at_side p.2.1 l) g ((h l).mpr hl)⟩
  obtain ⟨r,hr,tr,sr⟩ := pick i (.inl rfl)
  obtain ⟨u,hu,tu,su⟩ := pick j (.inr (.inl rfl))
  obtain ⟨v,hv,tv,sv⟩ := pick k (.inr (.inr rfl))
  exact ⟨_,⟨r,u,v,hr,hu,hv,rfl⟩,brick mt ij jk ki tr tu tv,brick ms ij jk ki sr su sv⟩

theorem ringPin (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (z : serves L i (flip b x k))
    (a : Skip x t i j k) (h : Skip x s i j k) (ne : t ≠ s)
    (mt : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (ms : s ∈ atPoint L (flip c (flip c (flip c x i) j) k)) :
    (∃ y, Vertex x b c i j k y ∧ t ∈ atPoint L y ∧ s ∈ atPoint L y ∧ 4 ≤ count L y) ∨
    ∃ l, (l=i ∨ l=j ∨ l=k) ∧ Pin t s l := by
  by_cases pin : ∃ l, (l=i ∨ l=j ∨ l=k) ∧ Pin t s l
  · exact .inr pin
  obtain ⟨y,hy,m,q⟩ := ringMeet cov p hi hj hk ij jk ki a h mt ms (fun l hl f => pin ⟨l,hl,f⟩)
  exact .inl ⟨y,hy,m,q,ringHit cov w p n rb rc qb qc hi hj hk ij jk ki u v z a h ne hy m q⟩

def FullAt (L : List (Box d)) (i : Fin d) (y : Window d) :=
  ∀ u, 2 ≤ count L (put y i u)

theorem FullAt.no (h : FullAt L i y) : ¬serves L i y := by
  rintro ⟨_,u,hole⟩
  have := h u
  omega

private theorem symbols (s t : Side) (u o : Cut) (p : isPair s = 1) (q : isPair t = 1)
    (ne : s ≠ t) (hs : edge s u = 1) (ht : edge t u = 1) :
    o = none ∨ o = u ∨ o = switch s u ∨ o = switch t u := by
  cases s <;> cases t <;> try contradiction
  cases u <;> cases o <;> decide +revert +kernel

private theorem full (cov : Double L) (p : Centre L x b c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (pos : ∀ y, Vertex x b c i j k y → ∃ e, e ∈ atPoint L y)
    (mt : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (l : Fin d) (hl : l=i ∨ l=j ∨ l=k) (one : isPair (axis t l) = 0) :
    FullAt L l (flip b (flip b (flip b x i) j) k) := by
  let y := flip b (flip b (flip b x i) j) k
  have side (r : Box d) (hr : r=b ∨ r=c) :
      Vertex x b c i j k (put y l (switch (axis r l) (axis x l))) := by
    rcases hl with rfl|rfl|rfl
    · refine ⟨r,b,b,hr,.inl rfl,.inl rfl,?_⟩
      unfold y Chart.flip
      rw [put_comm _ k l _ _ ki,put_comm _ j l _ _ ij.symm,put_twice,
        axis_put_other _ j k _ jk,axis_put_other _ l k _ ki.symm,axis_put_other _ l j _ ij,
        axis_put_other _ j k _ jk,axis_put_other _ l k _ ki.symm,axis_put_other _ l j _ ij]
    · refine ⟨b,r,b,.inl rfl,hr,.inl rfl,?_⟩
      unfold y Chart.flip
      rw [put_comm _ k l _ _ jk.symm,put_twice,
        axis_put_other _ l k _ jk,axis_put_other _ i k _ ki.symm,
        axis_put_other _ l k _ jk,axis_put_other _ i k _ ki.symm,axis_put_other _ i l _ ij]
    · refine ⟨b,b,r,.inl rfl,.inl rfl,hr,?_⟩
      unfold y Chart.flip
      rw [put_twice,axis_put_other _ j l _ jk,axis_put_other _ i l _ ki.symm]
  have gold : Gold L l x := by rcases hl with rfl|rfl|rfl <;> assumption
  obtain ⟨pb,pc,ne⟩ := p.sides cov (step_gold gold)
  intro o
  have mark : ∃ e, e ∈ atPoint L (put y l o) := by
    rcases symbols _ _ _ o pb pc ne (at_side p.2.1 l) (at_side p.2.2.1 l) with
      rfl|rfl|rfl|rfl
    · refine ⟨t,ringTurn mt none l ?_⟩
      generalize axis t l = a at *
      cases a <;> try contradiction
      decide +revert +kernel
    · exact ⟨b,ringTurn (Free.Cross.move (Free.Cross.move (Free.Cross.move p.2.1 i) j) k)
        _ l (at_side p.2.1 l)⟩
    · exact pos _ (side b (.inl rfl))
    · exact pos _ (side c (.inr rfl))
  obtain ⟨e,m⟩ := mark
  change 2 ≤ count L (put y l o)
  have nz : count L (put y l o) ≠ 0 := by
    rw [←point_size];intro h;rw [List.length_eq_zero_iff.mp h] at m;contradiction
  have par : count L (put y l o) % 4 + 2*carry L (put y l o) = 2 := carry_formula cov _
  omega

theorem ringStars (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (z : serves L i (flip b x k))
    (mt : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (ms : s ∈ atPoint L (flip c (flip c (flip c x i) j) k))
    (l : Fin d) (hl : l=i ∨ l=j ∨ l=k) (pin : Pin t s l) :
    FullAt L l (flip b (flip b (flip b x i) j) k) ∧
    FullAt L l (flip c (flip c (flip c x i) j) k) := by
  have pos (y) (hy : Vertex x b c i j k y) : ∃ e, e ∈ atPoint L y := by
    obtain ⟨e,_,m⟩ := ringSeed cov w p n rb rc qb qc hi hj hk ij jk ki u v z hy
    exact ⟨e,m⟩
  refine ⟨full cov p hi hj hk ij jk ki pos mt l hl pin.1,
    full cov p.swap hi hj hk ij jk ki ?_ ms l hl pin.2⟩
  rintro y ⟨r,s,a,hr,hs,ha,h⟩
  exact pos _ ⟨r,s,a,hr.symm,hs.symm,ha.symm,h⟩

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
