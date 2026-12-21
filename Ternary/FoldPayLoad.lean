import Ternary.FoldPayJoin

/-! A stronger transfer using the same arms for both four and five changes. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y z u : Window d}
  {b c : Box d}


noncomputable def origin (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if RegularPeak L x ∧ Gold L i x then 1 else 0

noncomputable def fanout (L : List (Box d)) (p : Window d) :=
  arm L p * sumI (fun i => allAt i (origin L i) p)

private theorem exists_s (e : allAt i (origin L i) x ≠ 0) :
    ∃ v, RegularPeak L (put x i v) ∧ Gold L i (put x i v) := by
  apply Classical.byContradiction;intro no
  have z (v) : origin L i (put x i v) = 0 := ite_eq_right (fun p => no ⟨v,p⟩)
  simp [allAt,sum4,sum3,z] at e

private theorem one_line (L : List (Box d)) (x : Window d) (i : Fin d) :
    allAt i (origin L i) x ≤ 1 := by
  by_cases e : allAt i (origin L i) x = 0
  · omega
  obtain ⟨v,⟨b,c,p⟩,g⟩ := exists_s e
  let y := put x i v
  have s := step_gold g
  obtain ⟨pb,pc,ne⟩ := p.pair.sides p.cov s
  have ord (f : Window d → Nat) : allAt i f x =
      f (put y i none) + f y + f (flip b y i) + f (flip c y i) := by
    have l := order _ _ _ pb pc ne (at_side p.pair.2.1 i) (at_side p.pair.2.2.1 i)
      (fun z => f (put y i z))
    rw [put_back] at l
    rw [show allAt i f x = allAt i f y by simp only [y,allAt,put_twice]]
    exact l
  have z (r : Window d) (q : count L r = 0 ∨ crowd L r < 5) : origin L i r = 0 := by
    apply ite_eq_right; rintro ⟨⟨_,_,l⟩,_⟩
    have := five l.cap l.five
    have := l.pair.1;omega
  have m := (extreme p.cov p.cap p.pair p.high p.rb p.rc p.qb p.qc).2.2 _ g
  rw [ord,z _ (.inl s.2),z (flip b y i) (.inr (by rw [show crowd L (flip b y i) = 3 from m.1];decide)),
      z (flip c y i) (.inr (by rw [show crowd L (flip c y i) = 3 from m.2];decide))]
  unfold origin;split <;> omega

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

private theorem reach (p : Window d) (e : arm L p = 1)
    (s : allAt i (origin L i) p = 1) :
    ∃ x, RegularPeak L x ∧ Gold L i x ∧ put x i (axis p i) = p ∧
       axis x i ≠ axis p i ∧ axis p i ≠ none := by
  obtain ⟨v,a,g⟩ := exists_s (by omega : allAt i (origin L i) p ≠ 0)
  let x := put p i v
  have o : put x i (axis p i) = p := by simp [x,put_twice,put_back]
  refine ⟨x,a,g,o,?_,?_⟩
  · intro q
    rw [←q,put_back] at o
    obtain ⟨_,_,r⟩ := a
    have m : crowd L x = 5 := five r.cap r.five
    rw [o] at m
    simp [arm,m] at e
  intro q
  rw [q] at o
  have m : count L (put x i none) = 0 := (step_gold g).2
  rw [o] at m;simp [arm,m] at e

theorem cap_arm (w : Five L) (p : Window d) :
    fanout L p ≤ 2 := by
  by_cases e : arm L p = 1
  case neg =>
    unfold arm at e;simp only [fanout,arm];split <;> grind
  rw [fanout,e,Nat.one_mul]
  apply Nat.le_of_not_gt;intro n
  obtain ⟨i,j,k,ij,ik,jk,si,sj,sk⟩ := three_bits (one_line L p) n
  obtain ⟨x,a,gi,mi,xi,oi⟩ := reach p e si
  obtain ⟨z,l,gj,mj,zj,oj⟩ := reach p e sj
  obtain ⟨u,r,gk,mk,uk,ok⟩ := reach p e sk
  have atp {x : Window d} {j : Fin d} (g : Gold L j x)
      (m : put x j (axis p j) = p) : serves L j p := by
    have t := keep (step_gold g).1 (axis p j)
    rwa [m] at t
  have move {x : Window d} {t v : Fin d} (a : RegularPeak L x)
      (g : Gold L t x) (o : serves L t p) (u : serves L v p) : Gold L v x := by
    have e : HubBox.g L x v = 1 := by
      rw [block_gold w (reg_high a) g];simp [component,linked o u]
    unfold HubBox.g at e;split at e <;> first | assumption | contradiction
  have pi := atp gi mi;have pj := atp gj mj;have pk := atp gk mk
  exact three_arms a l r ⟨gi,move a gi pi pj,move a gi pi pk⟩
    ⟨move l gj pj pi,gj,move l gj pj pk⟩
    ⟨move r gk pk pi,move r gk pk pj,gk⟩ ij ik jk mi mj mk xi zj uk oi oj ok


end Ternary.Active.Refine.Foot.Offset.Front.Purse
