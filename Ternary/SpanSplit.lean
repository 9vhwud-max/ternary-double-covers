import Ternary.RingCornersMass

/-! The ordinary intersection of two split extras is a rectangular family
of distinct heavy corners. Return it as a list for distance-three tariffs. -/

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y : Window d}
  {b c e f t s : Box d}

namespace Rim

abbrev Index := Fin 3 × Fin 3 × Fin 3

def box27 : List Index :=
  [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,2,2),
   (1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,2,2),
   (2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,1,2),(2,2,0),(2,2,1),(2,2,2)]

def binaryAt (r : Index) := decide (r.1 ≠ 2 ∧ r.2.1 ≠ 2 ∧ r.2.2 ≠ 2)

def sees (f : Bool → Fin 3 → Nat) (a b c : Bool) (r : Index) :=
  decide (f a r.1 = 1 ∧ f b r.2.1 = 1 ∧ f c r.2.2 = 1)

def joint (a b c m n p : Bool) (r : Index) :=
  binaryAt r && sees left a b c r && sees right m n p r

def width (t s : Box d) (i j k : Fin d) :=
  (isPair (axis t i) + isPair (axis s i)) *
  (isPair (axis t j) + isPair (axis s j)) *
  (isPair (axis t k) + isPair (axis s k))

private theorem nodup : box27.Nodup := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem census8 : ∀ a b c m n p : Bool,
    (box27.filter (joint a b c m n p)).length =
      (a.toNat+m.toNat)*(b.toNat+n.toNat)*(c.toNat+p.toNat) := by
  decide +kernel

def drawAt (x : Window d) (b c : Box d) (i j k : Fin d) (r : Index) :=
  site x b c i j k r.1 r.2.1 r.2.2

private theorem unique {α β : Type} {l : List α} (q : l.Nodup)
    (p : α → Bool) (f : α → β) (u : Function.Injective f) :
    ((l.filter p).map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨ne,m⟩ := List.nodup_cons.mp q
    rw [List.filter_cons];split
    · rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_,ih m⟩
      intro h
      obtain ⟨x,hx,e⟩ := List.mem_map.mp h
      exact ne (u e ▸ (List.mem_filter.mp hx).1)
    exact ih m

theorem unique27 (cov : Double L) (p : Centre L x b c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (f : Index → Bool) :
    ((box27.filter f).map (drawAt x b c i j k)).Nodup := by
  apply unique nodup
  rintro ⟨r,q,o⟩ ⟨r',q',o'⟩ e
  obtain ⟨rfl,rfl,rfl⟩ := inj (r:=r) (q:=q) (o:=o) (r':=r') (q':=q') (o':=o')
    cov p hi hj hk ij jk ki e
  rfl

private theorem ord (a b : Side) (u : Cut) (r : Fin 3)
    (pa : isPair a = 1) (pb : isPair b = 1) (ne : a ≠ b)
    (ma : edge a u = 1) (mb : edge b u = 1) (hr : r ≠ 2) :
    u ≠ none ∧ letter a b u r ≠ none := by
  cases a <;> cases b <;> try contradiction
  cases u <;> decide +revert +kernel

theorem ord3 (cov : Double L) (p : Centre L x b c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) {r : Index} (hr : binaryAt r = true) :
    let y := drawAt x b c i j k r
    ∀ u, (u=i ∨ u=j ∨ u=k → axis x u ≠ none ∧ axis y u ≠ none ∧ axis x u ≠ axis y u) ∧
      (¬(u=i ∨ u=j ∨ u=k) → axis y u = axis x u) := by
  intro y u
  have supp := support cov p hi hj hk ij jk ki r.1 r.2.1 r.2.2 u
  have good {l : Fin d} (g : Gold L l x) {v : Fin 3} (hv : v ≠ 2) :
      axis x l ≠ none ∧ entry x b c l v ≠ none := by
    obtain ⟨pb,pc,ne⟩ := p.sides cov (step_gold g)
    exact ord _ _ _ _ pb pc ne (at_side p.2.1 l) (at_side p.2.2.1 l) hv
  constructor
  · intro m
    have diff := (supp.mpr m).symm
    simp only [binaryAt,decide_eq_true_eq] at hr
    unfold y drawAt site
    refine ⟨?_,?_,diff⟩
    · rcases m with rfl|rfl|rfl
      · exact (good hi hr.1).1
      · exact (good hj hr.2.1).1
      · exact (good hk hr.2.2).1
    rcases m with rfl|rfl|rfl
    · rw [axis_put_other _ _ _ _ ki,axis_put_other _ _ _ _ ij.symm,axis_put_self]
      exact (good hi hr.1).2
    · rw [axis_put_other _ _ _ _ jk.symm,axis_put_self]
      exact (good hj hr.2.1).2
    · rw [axis_put_self]; exact (good hk hr.2.2).2
  intro m;exact Classical.byContradiction fun z => m (supp.mp z)

private theorem vertexAt (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    {r : Index} (h : binaryAt r = true) :
    Vertex x b c i j k (drawAt x b c i j k r) := by
  have pick (l : Fin d) (z : Fin 3) (m : z ≠ 2) :
      ∃ a, (a=b ∨ a=c) ∧ entry x b c l z = switch (axis a l) (axis x l) := by
    rcases (show z=0 ∨ z=1 by omega) with rfl|rfl
    · exact ⟨b,.inl rfl,rfl⟩
    · exact ⟨c,.inr rfl,rfl⟩
  simp only [binaryAt,decide_eq_true_eq] at h
  obtain ⟨a,ha,ea⟩ := pick i _ h.1
  obtain ⟨m,hm,em⟩ := pick j _ h.2.1
  obtain ⟨g,hg,eg⟩ := pick k _ h.2.2
  refine ⟨a,m,g,ha,hm,hg,?_⟩
  unfold drawAt site Chart.flip
  rw [ea,em,eg,axis_put_other _ _ _ _ jk,axis_put_other _ _ _ _ ki.symm,axis_put_other _ _ _ _ ij]

set_option maxHeartbeats 1200000 in
private theorem pattern (a b t : Side) (u : Cut)
    (pa : isPair a = 1) (pb : isPair b = 1) (ne : a ≠ b)
    (ma : edge a u = 1) (mb : edge b u = 1)
    (no : edge t u = 0) (m : edge t (switch a u) = 1) :
    ∀ r, edge t (letter a b u r) = left (bit t) r ∧
      edge t (letter b a u r) = right (bit t) r := by
  cases a <;> cases b <;> try contradiction
  cases t <;> cases u <;> decide +revert +kernel

private theorem cover {a : Box d}
    (mt : t ∈ atPoint L (flip a (flip a (flip a x i) j) k))
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    {r : Index}
    (hi : edge (axis t i) (entry x b c i r.1) = 1)
    (hj : edge (axis t j) (entry x b c j r.2.1) = 1)
    (hk : edge (axis t k) (entry x b c k r.2.2) = 1) :
    t ∈ atPoint L (drawAt x b c i j k r) := by
  have f := ringTurn (ringTurn (ringTurn mt _ i hi) _ j hj) _ k hk
  unfold Chart.flip at f
  rw [put_comm _ k i _ _ ki,put_comm _ k j _ _ jk.symm,put_twice,
    put_comm _ j i _ _ ij.symm,put_twice,put_twice] at f
  exact f

def seesT (t : Box d) (i j k : Fin d) :=
  sees left (bit (axis t i)) (bit (axis t j)) (bit (axis t k))

def seesS (s : Box d) (i j k : Fin d) :=
  sees right (bit (axis s i)) (bit (axis s j)) (bit (axis s k))

theorem marked27 (cov : Double L) (p : Centre L x b c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : Skip x t i j k) (h : Skip x s i j k)
    (mt : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (ms : s ∈ atPoint L (flip c (flip c (flip c x i) j) k)) (r : Index) :
    (seesT t i j k r = true → t ∈ atPoint L (drawAt x b c i j k r)) ∧
    (seesS s i j k r = true → s ∈ atPoint L (drawAt x b c i j k r)) := by
  have ext (l) (hl : l=i ∨ l=j ∨ l=k) (r : Fin 3) :
      edge (axis t l) (entry x b c l r) = left (bit (axis t l)) r ∧
      edge (axis s l) (entry x b c l r) = right (bit (axis s l)) r := by
    have gold : Gold L l x := by rcases hl with rfl|rfl|rfl <;> assumption
    obtain ⟨pb,pc,diff⟩ := p.sides cov (step_gold gold)
    have mb := at_side p.2.1 l
    have mc := at_side p.2.2.1 l
    exact ⟨(pattern _ _ _ _ pb pc diff mb mc ((a l).mpr hl) (ringMark mt ij jk ki l hl) r).1,
      (pattern _ _ _ _ pc pb diff.symm mc mb ((h l).mpr hl) (ringMark ms ij jk ki l hl) r).2⟩
  have ei := ext i (.inl rfl) r.1
  have ej := ext j (.inr (.inl rfl)) r.2.1
  have ek := ext k (.inr (.inr rfl)) r.2.2
  simp only [seesT,seesS,sees,decide_eq_true_eq,←ei.1,←ej.1,←ek.1,←ei.2,←ej.2,←ek.2]
  exact ⟨fun m => cover mt ij jk ki m.1 m.2.1 m.2.2,fun m => cover ms ij jk ki m.1 m.2.1 m.2.2⟩

theorem hits (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (z : serves L i (flip b x k))
    (a : Skip x t i j k) (h : Skip x s i j k) (ne : t ≠ s)
    (mt : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (ms : s ∈ atPoint L (flip c (flip c (flip c x i) j) k)) :
    ∃ D : List (Window d), D.Nodup ∧ D.length = width t s i j k ∧
      ∀ y ∈ D, 4 ≤ count L y ∧ ∀ u, (u=i ∨ u=j ∨ u=k → axis x u ≠ none ∧ axis y u ≠ none ∧ axis x u ≠ axis y u) ∧
      (¬(u=i ∨ u=j ∨ u=k) → axis y u = axis x u) := by
  let f := joint (bit (axis t i)) (bit (axis t j)) (bit (axis t k))
    (bit (axis s i)) (bit (axis s j)) (bit (axis s k))
  refine ⟨_,unique27 cov p hi hj hk ij jk ki f,?_,?_⟩
  · have bitEq (r : Side) : (bit r).toNat = isPair r := by cases r <;> rfl
    rw [List.length_map]
    unfold f width
    rw [census8]; simp only [bitEq]
  intro y my
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp my
  have e : (binaryAt r && seesT t i j k r && seesS s i j k r) = true := (List.mem_filter.mp m).2
  simp only [Bool.and_eq_true] at e
  have marks := marked27 cov p hi hj hk ij jk ki a h mt ms r
  exact ⟨ringHit cov w p n rb rc qb qc hi hj hk ij jk ki u v z a h ne
    (vertexAt ij jk ki e.1.1) (marks.1 e.1.2) (marks.2 e.2),
    ord3 cov p hi hj hk ij jk ki e.1.1⟩

end Rim

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
