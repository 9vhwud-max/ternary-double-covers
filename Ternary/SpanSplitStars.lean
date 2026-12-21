import Ternary.SpanSplitPay

/-! Positive starred sites and singleton completions of an unbalanced split.
All counts concern distinct actual windows, not just label multiplicities. -/

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y : Window d}
  {b c e f t s : Box d}

namespace Rim

def wet (a b c m n p : Bool) (r : Index) :=
  !binaryAt r && (sees left a b c r || sees right m n p r)

def lone (a b c m n p : Bool) (r : Index) :=
  !binaryAt r && (sees left a b c r != sees right m n p r)

def marks (f : Bool → Bool → Bool → Bool → Bool → Bool → Index → Bool)
    (t s : Box d) (i j k : Fin d) :=
  f (bit (axis t i)) (bit (axis t j)) (bit (axis t k))
    (bit (axis s i)) (bit (axis s j)) (bit (axis s k))

def stars (t s : Box d) (i j k : Fin d) :=
  (box27.filter (marks wet t s i j k)).length

def solos (t s : Box d) (i j k : Fin d) :=
  (box27.filter (marks lone t s i j k)).length

def span (t : Box d) (i j k : Fin d) :=
  isPair (axis t i) + isPair (axis t j) + isPair (axis t k)

def commonSpan (t s : Box d) (i j k : Fin d) :=
  isPair (axis t i)*isPair (axis s i) +
  isPair (axis t j)*isPair (axis s j) +
  isPair (axis t k)*isPair (axis s k)

set_option synthInstance.maxSize 10000 in
set_option maxHeartbeats 2000000 in
private theorem tally : ∀ a b c m n p : Bool,
    let H := (a.toNat+m.toNat)*(b.toNat+n.toNat)*(c.toNat+p.toNat)
    let A := (box27.filter (wet a b c m n p)).length
    let S := (box27.filter (lone a b c m n p)).length
    let X := 2^(a.toNat+b.toNat+c.toNat) + 2^(m.toNat+n.toNat+p.toNat)
    let Y := 2^(a.toNat*m.toNat + b.toNat*n.toNat + c.toNat*p.toNat)
    (A + X + Y = 16+H) ∧ (S + X + 2*Y = 16+2*H) ∧
    (4 ≤ H+A) ∧ (H+A < 8 → twins a b c m n p) ∧
    (H=0 → S < 6 → twins a b c m n p) ∧
    (H=0 ∨ H=Y) ∧
    (H=0 ↔ (a=false ∧ m=false) ∨ (b=false ∧ n=false) ∨ (c=false ∧ p=false)) := by
  unfold twins
  decide +kernel

theorem totals (t s : Box d) (i j k : Fin d) :
    let H := width t s i j k
    let A := stars t s i j k
    let S := solos t s i j k
    let X := 2^(span t i j k) + 2^(span s i j k)
    let Y := 2^(commonSpan t s i j k)
    (A + X + Y = 16+H) ∧ (S + X + 2*Y = 16+2*H) ∧
    (4 ≤ H+A) ∧ (H+A < 8 → Twins t s i j k) ∧
    (H=0 → S < 6 → Twins t s i j k) ∧
    (H=0 ∨ H=Y) ∧
    (H=0 ↔ Pin t s i ∨ Pin t s j ∨ Pin t s k) := by
  have be (a : Side) : (bit a).toNat = isPair a := by cases a <;> rfl
  have bz (a : Side) : bit a = false ↔ isPair a = 0 := by cases a <;> decide +revert +kernel
  have z := tally (bit (axis t i)) (bit (axis t j)) (bit (axis t k))
    (bit (axis s i)) (bit (axis s j)) (bit (axis s k))
  simp only [be,bz] at z
  exact z

theorem noPin (h : ¬Pin t s i) (u : ¬Pin t s j) (v : ¬Pin t s k) :
    width t s i j k = 2^(commonSpan t s i j k) := by
  obtain ⟨_,_,_,_,_,either,iff⟩ := totals t s i j k
  exact either.resolve_left (fun z => Or.elim (iff.mp z) h (fun m => Or.elim m u v))

def Star (x y : Window d) (i j k : Fin d) :=
  (∀ u, axis y u ≠ axis x u ↔ u=i ∨ u=j ∨ u=k) ∧
    ∃ l, (l=i ∨ l=j ∨ l=k) ∧ axis y l = none

private theorem starAt (cov : Double L) (p : Centre L x b c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) {r : Index} (m : binaryAt r = false) :
    Star x (drawAt x b c i j k r) i j k := by
  refine ⟨support cov p hi hj hk ij jk ki _ _ _,?_⟩
  have z : r.1=2 ∨ r.2.1=2 ∨ r.2.2=2 := by
    apply Classical.byContradiction;intro n
    simp only [not_or] at n
    simp [binaryAt,n] at m
  unfold drawAt site
  rcases z with l|l|l
  · refine ⟨i,.inl rfl,?_⟩
    rw [axis_put_other _ _ _ _ ki,axis_put_other _ _ _ _ ij.symm,axis_put_self,l];rfl
  · refine ⟨j,.inr (.inl rfl),?_⟩
    rw [axis_put_other _ _ _ _ jk.symm,axis_put_self,l];rfl
  · refine ⟨k,.inr (.inr rfl),?_⟩
    rw [axis_put_self,l];rfl

private theorem pos (cov : Double L) (m : e ∈ atPoint L y) : 2 ≤ count L y := by
  have nz : count L y ≠ 0 := by
    rw [←point_size];intro h;rw [List.length_eq_zero_iff.mp h] at m;contradiction
  have par : count L y % 4 + 2*carry L y = 2 := carry_formula cov _
  omega

theorem wetList (cov : Double L) (p : Centre L x b c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : Skip x t i j k) (h : Skip x s i j k)
    (mt : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (ms : s ∈ atPoint L (flip c (flip c (flip c x i) j) k)) :
    ∃ D : List (Window d), D.Nodup ∧ D.length = stars t s i j k ∧
      ∀ y ∈ D, Star x y i j k ∧ 2 ≤ count L y ∧ (t ∈ atPoint L y ∨ s ∈ atPoint L y) := by
  refine ⟨_,unique27 cov p hi hj hk ij jk ki (marks wet t s i j k),List.length_map _,?_⟩
  intro y my
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp my
  have e : (!binaryAt r && (seesT t i j k r || seesS s i j k r)) = true := (List.mem_filter.mp m).2
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true] at e
  have mt' := marked27 cov p hi hj hk ij jk ki a h mt ms r
  refine ⟨starAt cov p hi hj hk ij jk ki e.1,?_⟩
  rcases e.2 with m|m
  · exact ⟨pos cov (mt'.1 m),.inl (mt'.1 m)⟩
  exact ⟨pos cov (mt'.2 m),.inr (mt'.2 m)⟩

set_option maxHeartbeats 1200000 in
private theorem ext (a b t : Side) (u : Cut)
    (pa : isPair a = 1) (pb : isPair b = 1) (ne : a ≠ b)
    (ma : edge a u = 1) (mb : edge b u = 1)
    (no : edge t u = 0) (m : edge t (switch a u) = 1) :
    ∀ r, edge t (letter a b u r) = left (bit t) r ∧
      edge t (letter b a u r) = right (bit t) r := by
  cases a <;> cases b <;> try contradiction
  cases t <;> cases u <;> decide +revert +kernel

private theorem rev (cov : Double L) (p : Centre L x b c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : Skip x t i j k) (h : Skip x s i j k)
    (mt : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (ms : s ∈ atPoint L (flip c (flip c (flip c x i) j) k)) (r : Index) :
    (t ∈ atPoint L (drawAt x b c i j k r) → seesT t i j k r = true) ∧
    (s ∈ atPoint L (drawAt x b c i j k r) → seesS s i j k r = true) := by
  have val (l) (hl : l=i ∨ l=j ∨ l=k) (r : Fin 3) :
      edge (axis t l) (entry x b c l r) = left (bit (axis t l)) r ∧
      edge (axis s l) (entry x b c l r) = right (bit (axis s l)) r := by
    have gold : Gold L l x := by rcases hl with rfl|rfl|rfl <;> assumption
    obtain ⟨pb,pc,diff⟩ := p.sides cov (step_gold gold)
    have mb := at_side p.2.1 l
    have mc := at_side p.2.2.1 l
    exact ⟨(ext _ _ _ _ pb pc diff mb mc ((a l).mpr hl) (ringMark mt ij jk ki l hl) r).1,
      (ext _ _ _ _ pc pb diff.symm mc mb ((h l).mpr hl) (ringMark ms ij jk ki l hl) r).2⟩
  have ei := val i (.inl rfl) r.1
  have ej := val j (.inr (.inl rfl)) r.2.1
  have ek := val k (.inr (.inr rfl)) r.2.2
  simp only [seesT,seesS,sees,decide_eq_true_eq,←ei.1,←ej.1,←ek.1,←ei.2,←ej.2,←ek.2]
  constructor <;> intro m
  all_goals
    have l := at_side m i
    have q := at_side m j
    have o := at_side m k
    simp only [drawAt,site,axis_put_self,axis_put_other _ _ _ _ ki,
      axis_put_other _ _ _ _ ij.symm,axis_put_other _ _ _ _ jk.symm] at l q o
    exact ⟨l,q,o⟩

def New (L : List (Box d)) (x y : Window d) (b c t s e : Box d) (i j k : Fin d) :=
  e ∈ atPoint L y ∧ e ≠ b ∧ e ≠ c ∧ e ≠ t ∧ e ≠ s ∧
    (∀ l f, Gold L l x → Third L x b c l f → e ≠ f) ∧
    (∀ l, edge (axis e l) (axis x l) = 0 → l=i ∨ l=j ∨ l=k) ∧
    ∃ l, (l=i ∨ l=j ∨ l=k) ∧ axis y l = none ∧ isPair (axis e l) = 0

private theorem outside (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (sy : Star x y i j k) (m : e ∈ atPoint L y) (et : e ≠ t) (es : e ≠ s) :
    New L x y b c t s e i j k := by
  obtain ⟨supp,l,hl,z⟩ := sy
  have gold : Gold L l x := by rcases hl with rfl|rfl|rfl <;> assumption
  have one : isPair (axis e l) = 0 := by
    have a := at_side m l
    rw [z] at a
    have test (s : Side) : edge s none = 1 → isPair s = 0 := by
      cases s <;> decide +revert +kernel
    exact test _ a
  obtain ⟨pb,pc,_⟩ := p.sides cov (step_gold gold)
  refine ⟨m,?_,?_,et,es,?_,?_,l,hl,z,one⟩
  · intro eq;subst e;omega
  · intro eq;subst e;omega
  · rintro l' f g a rfl
    have := (carriers cov w p n rb rc g a gold).1
    omega
  intro r neg
  apply (supp r).mp;intro eq
  have hit := at_side m r
  rw [eq,neg] at hit;contradiction

theorem loneList (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : Skip x t i j k) (h : Skip x s i j k)
    (mt : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (ms : s ∈ atPoint L (flip c (flip c (flip c x i) j) k))
    (bt : count L (flip b (flip b (flip b x i) j) k) = 2)
    (cs : count L (flip c (flip c (flip c x i) j) k) = 2) :
    ∃ D : List (Window d), D.Nodup ∧ D.length = solos t s i j k ∧
      D = ((box27.filter (marks lone t s i j k)).map (drawAt x b c i j k)) ∧
      ∀ y ∈ D, Star x y i j k ∧ ∃ e, New L x y b c t s e i j k := by
  refine ⟨_,unique27 cov p hi hj hk ij jk ki (marks lone t s i j k),List.length_map _,rfl,?_⟩
  intro y my
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp my
  have e : (!binaryAt r && (seesT t i j k r != seesS s i j k r)) = true :=
    (List.mem_filter.mp m).2
  simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at e
  have sy := starAt cov p hi hj hk ij jk ki e.1
  refine ⟨sy,?_⟩
  have hit := marked27 cov p hi hj hk ij jk ki a h mt ms r
  have back := rev cov p hi hj hk ij jk ki a h mt ms r
  by_cases mr : seesT t i j k r = true
  · have ct : Centre L (flip b (flip b (flip b x i) j) k) t b :=
      ⟨bt,mt,Free.Cross.move (Free.Cross.move (Free.Cross.move p.2.1 i) j) k,(fresh p ij a).1⟩
    obtain ⟨e',me,et⟩ := other cov ct (hit.1 mr)
    have es : e' ≠ s := by intro eq;subst e';exact e.2 (mr.trans (back.2 me).symm)
    exact ⟨e',outside cov w p n rb rc hi hj hk sy me et es⟩
  have yes : seesS s i j k r = true := by grind
  have ct : Centre L (flip c (flip c (flip c x i) j) k) s c :=
    ⟨cs,ms,Free.Cross.move (Free.Cross.move (Free.Cross.move p.2.2.1 i) j) k,(fresh p ij h).2.1⟩
  obtain ⟨e',me,es⟩ := other cov ct (hit.2 yes)
  have et : e' ≠ t := by intro eq;subst e';exact mr (back.1 me)
  exact ⟨e',outside cov w p n rb rc hi hj hk sy me et es⟩

private def avoid (a b c : Fin 3) (r : Index) :=
  !binaryAt r && decide (r.1 ≠ a ∧ r.2.1 ≠ b ∧ r.2.2 ≠ c)

private theorem sevenMax : ∀ a b c : Fin 3, (box27.filter (avoid a b c)).length ≤ 7 := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private theorem miss (a b t : Side) (u : Cut)
    (pa : isPair a = 1) (pb : isPair b = 1) (ne : a ≠ b)
    (ma : edge a u = 1) (mb : edge b u = 1) :
    ∃ r, edge t (letter a b u r) ≠ 1 := by
  cases a <;> cases b <;> try contradiction
  cases t <;> cases u <;> decide +revert +kernel

private theorem smaller (I : List Index) (f g : Index → Bool)
    (h : ∀ r ∈ I, f r = true → g r = true) :
    (I.filter f).length ≤ (I.filter g).length := by
  induction I with
  | nil => exact Nat.le_refl _
  | cons r I ih =>
    have v := ih (fun z m => h z (List.mem_cons_of_mem _ m))
    by_cases m : f r = true
    · simp only [List.filter_cons,m,h r (by simp) m,ite_true,List.length_cons];omega
    rw [List.filter_cons,List.filter_cons,ite_eq_right m]
    split
    · rw [List.length_cons];omega
    exact v

theorem limit (cov : Double L) (p : Centre L x b c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (m : ∀ y ∈ ((box27.filter (marks lone t s i j k)).map (drawAt x b c i j k)),
      e ∈ atPoint L y) : solos t s i j k ≤ 7 := by
  have skipOne (l) (g : Gold L l x) : ∃ r, edge (axis e l) (entry x b c l r) ≠ 1 := by
    obtain ⟨pb,pc,diff⟩ := p.sides cov (step_gold g)
    exact miss _ _ _ _ pb pc diff (at_side p.2.1 l) (at_side p.2.2.1 l)
  obtain ⟨a,ma⟩ := skipOne _ hi
  obtain ⟨q,mq⟩ := skipOne _ hj
  obtain ⟨o,mo⟩ := skipOne _ hk
  refine Nat.le_trans (smaller _ _ _ ?_) (sevenMax a q o)
  intro r mr g
  have h := m _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨mr,g⟩,rfl⟩)
  have ei := at_side h i
  have ej := at_side h j
  have ek := at_side h k
  simp only [drawAt,site,axis_put_self,axis_put_other _ _ _ _ ki,
    axis_put_other _ _ _ _ ij.symm,axis_put_other _ _ _ _ jk.symm] at ei ej ek
  simp only [marks,lone,Bool.and_eq_true] at g
  simp only [avoid,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨g.1,fun w => ma (w ▸ ei),fun w => mq (w ▸ ej),fun w => mo (w ▸ ek)⟩

theorem twoNew (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (hi : Gold L i x) (hj : Gold L j x) (hk : Gold L k x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : Skip x t i j k) (h : Skip x s i j k)
    (mt : t ∈ atPoint L (flip b (flip b (flip b x i) j) k))
    (ms : s ∈ atPoint L (flip c (flip c (flip c x i) j) k))
    (bt : count L (flip b (flip b (flip b x i) j) k) = 2)
    (cs : count L (flip c (flip c (flip c x i) j) k) = 2)
    (many : 8 ≤ solos t s i j k) :
    ∃ y z e f, e ≠ f ∧ Star x y i j k ∧ Star x z i j k ∧
      New L x y b c t s e i j k ∧ New L x z b c t s f i j k := by
  obtain ⟨D,_,len,de,hits⟩ := loneList cov w p n rb rc hi hj hk ij jk ki a h mt ms bt cs
  obtain ⟨y,my⟩ := List.exists_mem_of_length_pos (by omega : 0 < D.length)
  obtain ⟨sy,e,he⟩ := hits y my
  apply Classical.byContradiction; intro no
  have all : ∀ z ∈ ((box27.filter (marks lone t s i j k)).map (drawAt x b c i j k)),
      e ∈ atPoint L z := by
    intro z mz
    obtain ⟨sz,f,hf⟩ := hits z (de.symm ▸ mz)
    have eq : e=f := Classical.byContradiction fun bad => no ⟨y,z,e,f,bad,sy,sz,he,hf⟩
    exact eq.symm ▸ hf.1
  have := limit cov p hi hj hk ij jk ki all
  omega

set_option synthInstance.maxSize 10000 in
set_option maxHeartbeats 1500000 in
private theorem ladder : ∀ a b c m n p : Bool,
    let H := (a.toNat+m.toNat)*(b.toNat+n.toNat)*(c.toNat+p.toNat)
    let S := (box27.filter (lone a b c m n p)).length
    let l := a.toNat+b.toNat+c.toNat
    let r := m.toNat+n.toNat+p.toNat
    (H=8 ↔ l=3 ∧ r=3) ∧
    (H=0 → twins a b c m n p ∨ (S=6 ∧ ((l=1 ∧ r=2) ∨ (l=2 ∧ r=1))) ∨ 8 ≤ S) := by
  unfold twins
  decide +kernel

theorem levels (t s : Box d) (i j k : Fin d) :
    let H := width t s i j k
    let S := solos t s i j k
    let l := span t i j k
    let r := span s i j k
    (H=8 ↔ l=3 ∧ r=3) ∧
    (H=0 → Twins t s i j k ∨ (S=6 ∧ ((l=1 ∧ r=2) ∨ (l=2 ∧ r=1))) ∨ 8 ≤ S) := by
  have be (a : Side) : (bit a).toNat = isPair a := by cases a <;> rfl
  have z := ladder (bit (axis t i)) (bit (axis t j)) (bit (axis t k))
    (bit (axis s i)) (bit (axis s j)) (bit (axis s k))
  simp only [be] at z
  exact z

end Rim

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
