import Ternary.PrismLowGlobal

/-! The two-carrier arm bound also holds below the peak threshold.
Here a regular frame uses all five gold axes, but need not have bill above 18.
The switching argument follows FoldPayArm, with that hypothesis removed. -/
namespace Ternary.PrismLow
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Junction
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}

variable {i j k : Fin d} {z u : Window d} {b c : Box d}

structure Frame (L : List (Box d)) (x : Window d) (b c : Box d) : Prop where
  cov : Double L
  cap : Five L
  pair : Centre L x b c
  five : Front.rich L x = 5
  rb : Regular L x b
  rc : Regular L x c
  qb : Quiet L x b
  qc : Quiet L x c

def Smooth (L : List (Box d)) (x : Window d) := ∃ b c, Frame L x b c

theorem odd_rigid (s : Smooth L x) : Junction.rigid L x % 2 = 1 := by
  obtain ⟨b,c,p⟩ := s
  rw [rigidity p.cov p.cap p.pair p.five]
  exact HubBox.odd p.cov p.cap p.pair p.five p.rb p.rc p.qb p.qc

theorem low_rigid (s : Smooth L x) (f : Junction.bill L x ≤ 18)
    (e : 12 < Junction.bill L x) : Junction.rigid L x < 4 := by
  have := odd_rigid s
  have := (branches (by omega : Junction.bill L x ≠ 0)).2
  have := (above e).2
  obtain ⟨b,c,p⟩ := s
  have := subset L x
  have := p.five
  omega

private theorem branch (h : Smooth L x) (g : Gold L i x) (v : Cut)
    (n : v ≠ none) (a : axis x i ≠ v) :
    ∃ b c, Frame L x b c ∧ put x i v = flip b x i := by
  obtain ⟨b,c,r⟩ := h
  have p := r.pair
  obtain ⟨pb,pc,ne⟩ := p.sides r.cov (step_gold g)
  let F := fun t : Cut => if t=v then 1 else 0
  have t := order _ _ _ pb pc ne (at_side p.2.1 i) (at_side p.2.2.1 i) F
  have l : sum4 F = 1 := by
    cases v with
    | none => contradiction
    | some s =>
      rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;> simp [F,sum4,sum3]
  rw [l] at t
  simp only [F,Ne.symm n,ite_false,a,Nat.zero_add] at t
  split at t
  · rename_i e
    exact ⟨b,c,r,by unfold Chart.flip;rw [e]⟩
  split at t
  · rename_i e
    exact ⟨c,b,⟨r.cov,r.cap,p.swap,r.five,r.rc,r.rb,r.qc,r.qb⟩,by unfold Chart.flip;rw [e]⟩
  contradiction

theorem incompatible (p : Frame L x b c) (a : Gold L i x) (q : Gold L j x)
    (m : Gold L i z) (n : Gold L j z) (d : i ≠ j) (f : flip b x i = flip b z j) : False := by
  have t := tournament p.cov p.cap p.pair p.five p.rb p.rc p.qb p.qc a q d
  have u : serves L j (flip b x i) := by rw [f];exact keep (step_gold n).1 _
  have v : serves L i (flip b x j) := by
    have s : flip b x j = flip b z i := by
      rw [←flip_back b z j] -- restore z after the exchange
      rw [←f,flip_comm b x i j,flip_back]
    rw [s];exact keep (step_gold m).1 _
  simp [vote,u,v] at t

private theorem three_hands {p : Window d} (a : Smooth L x) (l : Smooth L z)
    (r : Smooth L u) (gx : Gold L i x ∧ Gold L j x ∧ Gold L k x)
    (gz : Gold L i z ∧ Gold L j z ∧ Gold L k z)
    (gu : Gold L i u ∧ Gold L j u ∧ Gold L k u)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (mx : put x i (axis p i) = p) (mz : put z j (axis p j) = p)
    (mu : put u k (axis p k) = p)
    (ix : axis x i ≠ axis p i) (jz : axis z j ≠ axis p j) (ku : axis u k ≠ axis p k)
    (oi : axis p i ≠ none) (oj : axis p j ≠ none) (ok : axis p k ≠ none) : False := by
  obtain ⟨b,c,px,ex⟩ := branch a gx.1 _ oi ix
  obtain ⟨e,f,pz,ez⟩ := branch l gz.2.1 _ oj jz
  obtain ⟨s,t,pu,eu⟩ := branch r gu.2.2 _ ok ku
  rw [mx] at ex;rw [mz] at ez;rw [mu] at eu
  have be : b ≠ e := by
    rintro rfl;exact incompatible px gx.1 gx.2.1 gz.1 gz.2.1 ij (ex.symm.trans ez)
  have bs : b ≠ s := by
    rintro rfl;exact incompatible px gx.1 gx.2.2 gu.1 gu.2.2 ik (ex.symm.trans eu)
  have es : e ≠ s := by
    rintro rfl;exact incompatible pz gz.2.1 gz.2.2 gu.2.1 gu.2.2 jk (ez.symm.trans eu)
  have mb : b ∈ atPoint L p := by rw [ex];exact Free.Cross.move px.pair.2.1 i
  have me : e ∈ atPoint L p := by rw [ez];exact Free.Cross.move pz.pair.2.1 j
  have ms : s ∈ atPoint L p := by rw [eu];exact Free.Cross.move pu.pair.2.1 k
  have pos : count L p ≠ 0 := by
    rw [←point_size];intro z;rw [List.length_eq_zero_iff.mp z] at mb;contradiction
  have weak : OnWeak L i p := by rw [ex]; exact (fixed _ _ _ _).mpr gx.1.1.1
  obtain ⟨g,v,q⟩ := two (positive px.cov weak pos)
  simp only [q,List.mem_cons,List.not_mem_nil,or_false] at mb me ms
  grind


private theorem three_bits {M : Fin d → Nat} (b : ∀ i, M i ≤ 1) (s : 2 < sumI M) :
    ∃ i j k : Fin d, i≠j ∧ i≠k ∧ j≠k ∧ M i=1 ∧ M j=1 ∧ M k=1 := by
  obtain ⟨i,mi⟩ := chooseOne b (by omega)
  have a := dropped mi
  have bb (t) : dropAxis M i t ≤ 1 := by unfold dropAxis;split <;> simp [b]
  obtain ⟨j,mj⟩ := chooseOne bb (by omega)
  have c := dropped mj
  have cc (t) : dropAxis (dropAxis M i) j t ≤ 1 := by unfold dropAxis;grind
  obtain ⟨k,mk⟩ := chooseOne cc (by omega)
  refine ⟨i,j,k,?_⟩
  unfold dropAxis at mj mk
  grind


def ZeroFour (L : List (Box d)) (x : Window d) :=
  Hub L x ∧ crowd L x = 4 ∧ Junction.bill L x = 0

noncomputable def zeroFlag (L : List (Box d)) (x : Window d) :=
  if ZeroFour L x then 1 else 0

noncomputable def entry (L : List (Box d)) (i : Fin d) (y : Window d) :=
  if ZeroFour L y ∧ Bridge L i y then 1 else 0

noncomputable def smoothFlag (L : List (Box d)) (x : Window d) :=
  if Smooth L x then 1 else 0

noncomputable def useAt (L : List (Box d)) (y : Window d) (i : Fin d) :=
  entry L i y * allAt i (smoothFlag L) y

private theorem bound (h : Double L) (w : Five L) (y : Window d) (i : Fin d) :
    useAt L y i ≤ 1 := by
  have le (x) : smoothFlag L x ≤ receiver L x := by
    by_cases s : Smooth L x
    · obtain ⟨b,c,p⟩ := s
      simp [smoothFlag,receiver,p.pair.1,five p.cap p.five]
      split <;> omega
    simp [smoothFlag,s]
  unfold useAt entry;split
  · rename_i g
    rw [Nat.one_mul,←five_end h w g.2]
    simp only [allAt,sum4,sum3]
    repeat' first | apply Nat.add_le_add | exact le _
  simp

private theorem reach (s : useAt L y i = 1) :
    ∃ x, Smooth L x ∧ Gold L i x ∧ put x i (axis y i) = y ∧
       axis x i ≠ axis y i ∧ axis y i ≠ none := by
  unfold useAt entry at s
  split at s
  case isFalse => omega
  rename_i g
  obtain ⟨v,a⟩ : ∃ v, Smooth L (put y i v) := by
    apply Classical.byContradiction;intro no
    have z (v) : ¬ Smooth L (put y i v) := fun a => no ⟨v,a⟩
    simp [allAt,sum4,sum3,smoothFlag,z] at s
  let x := put y i v
  have o : put x i (axis y i) = y := by simp [x,put_twice,put_back]
  have q : Gold L i x := (gold_fixed _ _ _ _).mpr g.2.1
  refine ⟨x,a,q,o,?_,?_⟩
  · intro e;rw [←e,put_back] at o
    obtain ⟨_,_,r⟩ := a
    have m : crowd L x = 5 := five r.cap r.five
    rw [o] at m;have := g.1.2.1;omega
  intro e;rw [e] at o
  have m : count L (put x i none) = 0 := (step_gold q).2
  rw [o] at m;have := g.1.1.1;omega

theorem two_arms (h : Double L) (w : Five L) (p : Window d) :
    sumI (useAt L p) ≤ 2 * zeroFlag L p := by
  by_cases e : ZeroFour L p
  case neg =>
    have z (i) : useAt L p i = 0 := by simp [useAt,entry,e]
    rw [funext z,sumI_zero];omega
  rw [zeroFlag,ite_eq_left e,Nat.mul_one]
  apply Nat.le_of_not_gt;intro n
  obtain ⟨i,j,k,ij,ik,jk,si,sj,sk⟩ := three_bits (bound h w p) n
  obtain ⟨x,a,gi,mi,xi,oi⟩ := reach si
  obtain ⟨z,l,gj,mj,zj,oj⟩ := reach sj
  obtain ⟨u,r,gk,mk,uk,ok⟩ := reach sk
  have atp {x : Window d} {j : Fin d} (g : Gold L j x)
      (m : put x j (axis p j) = p) : serves L j p := by
    have t := keep (step_gold g).1 (axis p j)
    rwa [m] at t
  have move {x : Window d} {t v : Fin d} (a : Smooth L x)
      (g : Gold L t x) (o : serves L t p) (u : serves L v p) : Gold L v x := by
    obtain ⟨_,_,f⟩ := a
    have e : HubBox.g L x v = 1 := by
      have b (j) : HubBox.g L x j ≤ component L t j := by
        by_cases q : Gold L j x
        · simp [HubBox.g,q,component,linked (step_gold g).1 (step_gold q).1]
        simp [HubBox.g,q]
      have eq : HubBox.g L x = component L t :=
        funext (full_sum b (Nat.le_antisymm (sumI_mono b)
          (by have m : sumI (HubBox.g L x) = 5 := f.five;have := w t;omega)))
      rw [eq];simp [component,linked o u]
    unfold HubBox.g at e;split at e <;> first | assumption | contradiction
  have pi := atp gi mi;have pj := atp gj mj;have pk := atp gk mk
  exact three_hands a l r ⟨gi,move a gi pi pj,move a gi pi pk⟩
    ⟨move l gj pj pi,gj,move l gj pj pk⟩
    ⟨move r gk pk pi,move r gk pk pj,gk⟩ ij ik jk mi mj mk xi zj uk oi oj ok

end Ternary.PrismLow
