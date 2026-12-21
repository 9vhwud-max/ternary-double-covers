import Ternary.RingCornersSide

/-! The 27 windows obtained by changing just the cycle coordinates.
Three guaranteed binary marks per site at most (one original plus two
extra boxes) yield a sharp parity-rounded lower bound by a 64-mask test. -/

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y : Window d}
  {b c e f t s : Box d}

namespace Rim

def letter (a b : Side) (u : Cut) (r : Fin 3) : Cut :=
  if r=0 then switch a u else if r=1 then switch b u else none

def entry (x : Window d) (b c : Box d) (i : Fin d) :=
  letter (axis b i) (axis c i) (axis x i)

def site (x : Window d) (b c : Box d) (i j k : Fin d) (r q o : Fin 3) :=
  put (put (put x i (entry x b c i r)) j (entry x b c j q)) k (entry x b c k o)

def area (f : Fin 3 → Fin 3 → Fin 3 → Nat) :=
  sum3 (fun r => sum3 (fun q => sum3 (f r q)))

def weight (L : List (Box d)) (x : Window d) (b c : Box d) (i j k : Fin d) :=
  area (fun r q o => count L (site x b c i j k r q o))

def bit (t : Side) : Bool := decide (isPair t = 1)

def ordinary (r : Fin 3) := if r = 2 then 0 else 1
def left (p : Bool) (r : Fin 3) := if p then ordinary r else if r=1 then 0 else 1
def right (p : Bool) (r : Fin 3) := if p then ordinary r else if r=0 then 0 else 1

def floor (a h g : Nat) := a+h+g + (a+h+g)%2
def score (a h g m n p : Bool) :=
  area (fun r q o => floor
    (ordinary r * ordinary q * ordinary o)
    (left a r * left h q * left g o)
    (right m r * right n q * right p o))

def twins (a h g m n p : Bool) :=
  a=m ∧ h=n ∧ g=p ∧ a.toNat+h.toNat+g.toNat=2

set_option maxHeartbeats 1500000 in
theorem table : ∀ a h g m n p : Bool,
    24 ≤ score a h g m n p ∧
    (score a h g m n p < 32 → twins a h g m n p) := by
  unfold twins
  decide +kernel

set_option synthInstance.maxSize 4000 in
private theorem letters (a b : Side) (u : Cut)
    (pa : isPair a = 1) (pb : isPair b = 1) (ne : a ≠ b)
    (ma : edge a u = 1) (mb : edge b u = 1) :
    (∀ r, letter a b u r ≠ u) ∧
      (∀ r s, letter a b u r = letter a b u s → r=s) := by
  cases a <;> cases b <;> try contradiction
  cases u <;> decide +revert +kernel

private theorem legal (cov : Double L) (p : Centre L x b c) (hi : Gold L i x) :
    (∀ r, entry x b c i r ≠ axis x i) ∧
      (∀ r s, entry x b c i r = entry x b c i s → r=s) := by
  obtain ⟨pa,pb,ne⟩ := p.sides cov (step_gold hi)
  exact letters _ _ _ pa pb ne (at_side p.2.1 i) (at_side p.2.2.1 i)

theorem support (cov : Double L) (p : Centre L x b c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (r q o : Fin 3) (l : Fin d) :
    axis (site x b c i j k r q o) l ≠ axis x l ↔ l=i ∨ l=j ∨ l=k := by
  unfold site
  constructor
  · intro n
    apply Classical.byContradiction;intro v
    simp only [not_or] at v
    rw [axis_put_other _ _ _ _ (Ne.symm v.2.2),axis_put_other _ _ _ _ (Ne.symm v.2.1),
      axis_put_other _ _ _ _ (Ne.symm v.1)] at n
    contradiction
  rintro (rfl|rfl|rfl)
  · rw [axis_put_other _ _ _ _ ki,axis_put_other _ _ _ _ ij.symm,axis_put_self]
    exact (legal cov p hi).1 r
  · rw [axis_put_other _ _ _ _ jk.symm,axis_put_self];exact (legal cov p hj).1 q
  · rw [axis_put_self];exact (legal cov p hk).1 o

theorem inj (cov : Double L) (p : Centre L x b c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) {r q o r' q' o' : Fin 3}
    (e : site x b c i j k r q o = site x b c i j k r' q' o') :
    r=r' ∧ q=q' ∧ o=o' := by
  have h (l) := congrArg (fun w : Window d => axis w l) e
  have u := h i; have v := h j; have z := h k
  simp only [site,axis_put_self,axis_put_other _ _ _ _ ki,
    axis_put_other _ _ _ _ ij.symm,axis_put_other _ _ _ _ jk.symm] at u v z
  exact ⟨(legal cov p hi).2 _ _ u,(legal cov p hj).2 _ _ v,(legal cov p hk).2 _ _ z⟩

set_option maxHeartbeats 1200000 in
private theorem pattern (a b t : Side) (u : Cut)
    (pa : isPair a = 1) (pb : isPair b = 1) (ne : a ≠ b)
    (ma : edge a u = 1) (mb : edge b u = 1)
    (no : edge t u = 0) (m : edge t (switch a u) = 1) :
    ∀ r, edge t (letter a b u r) = left (bit t) r ∧
      edge t (letter b a u r) = right (bit t) r := by
  cases a <;> cases b <;> try contradiction
  cases t <;> cases u <;> decide +revert +kernel

private theorem threeMono {f g : Fin 3 → Nat} (h : ∀ r, f r ≤ g r) : sum3 f ≤ sum3 g :=
  Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (h 2)

private theorem mono {f g : Fin 3 → Fin 3 → Fin 3 → Nat}
    (h : ∀ r q o, f r q o ≤ g r q o) : area f ≤ area g :=
  threeMono fun r => threeMono fun q => threeMono (h r q)

private theorem mul1 {r q : Nat} : r*q=1 ↔ r=1 ∧ q=1 :=
  ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h,Nat.eq_one_of_mul_eq_one_left h⟩,
    by rintro ⟨rfl,rfl⟩;rfl⟩

private theorem binary (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    {r q o : Fin 3} (h : ordinary r * ordinary q * ordinary o = 1) :
    Vertex x b c i j k (site x b c i j k r q o) := by
  have pick (l : Fin d) (z : Fin 3) (m : ordinary z = 1) :
      ∃ a, (a=b ∨ a=c) ∧ entry x b c l z = switch (axis a l) (axis x l) := by
    rcases (show z=0 ∨ z=1 ∨ z=2 by omega) with rfl|rfl|rfl
    · exact ⟨b,.inl rfl,rfl⟩
    · exact ⟨c,.inr rfl,rfl⟩
    contradiction
  simp only [mul1] at h
  obtain ⟨a,ha,ea⟩ := pick i r h.1.1
  obtain ⟨m,hm,em⟩ := pick j q h.1.2
  obtain ⟨g,hg,eg⟩ := pick k o h.2
  refine ⟨a,m,g,ha,hm,hg,?_⟩
  unfold site Chart.flip
  rw [ea,em,eg,axis_put_other _ _ _ _ jk,axis_put_other _ _ _ _ ki.symm,axis_put_other _ _ _ _ ij]

private theorem cover {a : Box d}
    (mt : t ∈ atPoint L (flip a (flip a (flip a x i) j) k))
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    {r q o : Fin 3}
    (hi : edge (axis t i) (entry x b c i r) = 1)
    (hj : edge (axis t j) (entry x b c j q) = 1)
    (hk : edge (axis t k) (entry x b c k o) = 1) :
    t ∈ atPoint L (site x b c i j k r q o) := by
  have f := ringTurn (ringTurn (ringTurn mt _ i hi) _ j hj) _ k hk
  unfold Chart.flip at f
  rw [put_comm _ k i _ _ ki,put_comm _ k j _ _ jk.symm,put_twice,
    put_comm _ j i _ _ ij.symm,put_twice,put_twice] at f
  exact f

private theorem pos (cov : Double L) (m : e ∈ atPoint L y) : 2 ≤ count L y := by
  have nz : count L y ≠ 0 := by
    rw [←point_size];intro h;rw [List.length_eq_zero_iff.mp h] at m;contradiction
  have par : count L y % 4 + 2*carry L y = 2 := carry_formula cov _
  omega

private theorem round {a h g n : Nat} (ba : a ≤ 1) (bh : h ≤ 1) (bg : g ≤ 1)
    (pa : a=1 → 2 ≤ n) (ph : h=1 → 2 ≤ n) (pg : g=1 → 2 ≤ n)
    (heavy : a=1 → h=1 → g=1 → 4 ≤ n) :
    floor a h g ≤ n := by
  unfold floor;omega

private theorem ob (r q o : Fin 3) : ordinary r * ordinary q * ordinary o ≤ 1 := by
  decide +revert +kernel
private theorem lb (a h g : Bool) (r q o : Fin 3) : left a r * left h q * left g o ≤ 1 := by
  decide +revert +kernel
private theorem rbnd (a h g : Bool) (r q o : Fin 3) : right a r * right h q * right g o ≤ 1 := by
  decide +revert +kernel

theorem base (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (z : serves L i (flip b x k)) :
    16 ≤ weight L x b c i j k := by
  let f := fun r q o => 2*(ordinary r * ordinary q * ordinary o)
  have sum : area f = 16 := by unfold f; decide +kernel
  rw [←sum]
  unfold weight
  apply mono
  intro r q o
  unfold f
  by_cases h : ordinary r * ordinary q * ordinary o = 1
  · rw [h,Nat.mul_one]
    obtain ⟨_,_,m⟩ := ringSeed cov w p n rb rc qb qc hi hj hk ij jk ki u v z
      (binary ij jk ki h)
    exact pos cov m
  have := ob r q o;omega

def masks (t s : Box d) (i j k : Fin d) :=
  score (bit (axis t i)) (bit (axis t j)) (bit (axis t k))
    (bit (axis s i)) (bit (axis s j)) (bit (axis s k))

def Twins (t s : Box d) (i j k : Fin d) :=
  twins (bit (axis t i)) (bit (axis t j)) (bit (axis t k))
    (bit (axis s i)) (bit (axis s j)) (bit (axis s k))

theorem bound (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (z : serves L i (flip b x k))
    (a : Skip x t i j k) (h : Skip x s i j k) (ne : t ≠ s)
    (mt : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (ms : s ∈ atPoint L (flip c (flip c (flip c x i) j) k)) :
    masks t s i j k ≤ weight L x b c i j k := by
  have ext (l) (hl : l=i ∨ l=j ∨ l=k) (r : Fin 3) :
      edge (axis t l) (entry x b c l r) = left (bit (axis t l)) r ∧
      edge (axis s l) (entry x b c l r) = right (bit (axis s l)) r := by
    have gold : Gold L l x := by rcases hl with rfl|rfl|rfl <;> assumption
    obtain ⟨pb,pc,diff⟩ := p.sides cov (step_gold gold)
    have mb := at_side p.2.1 l
    have mc := at_side p.2.2.1 l
    exact ⟨(pattern _ _ _ _ pb pc diff mb mc ((a l).mpr hl) (ringMark mt ij jk ki l hl) r).1,
      (pattern _ _ _ _ pc pb diff.symm mc mb ((h l).mpr hl) (ringMark ms ij jk ki l hl) r).2⟩
  unfold masks score weight
  apply mono
  intro r q o
  have ei := ext i (.inl rfl) r
  have ej := ext j (.inr (.inl rfl)) q
  have ek := ext k (.inr (.inr rfl)) o
  have tm : left (bit (axis t i)) r * left (bit (axis t j)) q *
      left (bit (axis t k)) o = 1 → t ∈ atPoint L (site x b c i j k r q o) := by
    rw [←ei.1,←ej.1,←ek.1,mul1,mul1]
    exact fun m => cover mt ij jk ki m.1.1 m.1.2 m.2
  have sm : right (bit (axis s i)) r * right (bit (axis s j)) q *
      right (bit (axis s k)) o = 1 → s ∈ atPoint L (site x b c i j k r q o) := by
    rw [←ei.2,←ej.2,←ek.2,mul1,mul1]
    exact fun m => cover ms ij jk ki m.1.1 m.1.2 m.2
  refine round (ob r q o)
    (lb (bit (axis t i)) (bit (axis t j)) (bit (axis t k)) r q o)
    (rbnd (bit (axis s i)) (bit (axis s j)) (bit (axis s k)) r q o) ?_ ?_ ?_ ?_
  · intro f
    obtain ⟨_,_,m⟩ := ringSeed cov w p n rb rc qb qc hi hj hk ij jk ki u v z
      (binary ij jk ki f)
    exact pos cov m
  · exact fun f => pos cov (tm f)
  · exact fun f => pos cov (sm f)
  exact fun f p' q' => ringHit cov w p n rb rc qb qc hi hj hk ij jk ki u v z
    a h ne (binary ij jk ki f) (tm p') (sm q')

theorem cost (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (z : serves L i (flip b x k))
    (a : Skip x t i j k) (h : Skip x s i j k) (ne : t ≠ s)
    (mt : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (ms : s ∈ atPoint L (flip c (flip c (flip c x i) j) k)) :
    24 ≤ weight L x b c i j k ∧ (weight L x b c i j k < 32 → Twins t s i j k) := by
  have cost := bound cov w p n rb rc qb qc hi hj hk ij jk ki u v z a h ne mt ms
  have f := table (bit (axis t i)) (bit (axis t j)) (bit (axis t k))
    (bit (axis s i)) (bit (axis s j)) (bit (axis s k))
  exact ⟨Nat.le_trans f.1 cost,fun less => f.2 (Nat.lt_of_le_of_lt cost less)⟩

private theorem common {a b c m n p : Side}
    (h : twins (bit a) (bit b) (bit c) (bit m) (bit n) (bit p)) :
    (isPair a=0 ∧ isPair m=0) ∨ (isPair b=0 ∧ isPair n=0) ∨
      (isPair c=0 ∧ isPair p=0) := by
  have z (r : Side) : (bit r).toNat = isPair r := by cases r <;> rfl
  obtain ⟨e,f,g,q⟩ := h
  rw [z,z,z] at q
  have am := congrArg Bool.toNat e
  have bn := congrArg Bool.toNat f
  have cp := congrArg Bool.toNat g
  rw [z,z] at am bn cp
  omega

/-- A single pair of witnesses certifies the mass and support alternatives. -/
theorem fork (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (u : serves L j (flip b x i)) (v : serves L k (flip b x j))
    (z : serves L i (flip b x k)) :
    16 ≤ weight L x b c i j k ∧
    ∃ t s, Skip x t i j k ∧ Skip x s i j k ∧
      t ∈ atPoint L (flip b (flip b (flip b x i) j) k) ∧
      s ∈ atPoint L (flip c (flip c (flip c x i) j) k) ∧
      ((t = s ∧ Cube L x b c t i j k) ∨
       (t ≠ s ∧ 24 ≤ weight L x b c i j k ∧
        (32 ≤ weight L x b c i j k ∨
         (Twins t s i j k ∧ ∃ l, (l=i ∨ l=j ∨ l=k) ∧ Pin t s l ∧
          FullAt L l (flip b (flip b (flip b x i) j) k) ∧
          FullAt L l (flip c (flip c (flip c x i) j) k))))) := by
  obtain ⟨t,s,mt,ms,a,h,eq⟩ := two_sided cov w p n rb rc qb qc hi hj hk ij jk ki u v z
  refine ⟨base cov w p n rb rc qb qc hi hj hk ij jk ki u v z,t,s,a,h,mt,ms,?_⟩
  by_cases e : t=s
  · exact .inl ⟨e,(eq e).2⟩
  obtain ⟨cost,f⟩ := cost cov w p n rb rc qb qc hi hj hk ij jk ki u v z a h e mt ms
  refine .inr ⟨e,cost,?_⟩
  by_cases high : 32 ≤ weight L x b c i j k
  · exact .inl high
  have twins' := f (Nat.lt_of_not_le high)
  have pin : ∃ l, (l=i ∨ l=j ∨ l=k) ∧ Pin t s l := by
    rcases common twins' with r|r|r
    · exact ⟨i,.inl rfl,r⟩
    · exact ⟨j,.inr (.inl rfl),r⟩
    · exact ⟨k,.inr (.inr rfl),r⟩
  obtain ⟨l,hl,hn⟩ := pin
  exact .inr ⟨twins',l,hl,hn,ringStars cov w p n rb rc qb qc hi hj hk ij jk ki u v z mt ms l hl hn⟩

end Rim

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
