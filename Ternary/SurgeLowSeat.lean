import Ternary.SurgeLowPorts

/-! Only one smooth premium can reach a four-end, even on different axes. -/
namespace Ternary.SurgeLow
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Junction PrismLow
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}
variable {i j k l : Fin d} {z p : Window d} {b c e f g a : Box d}


def Premium (L : List (Box d)) (x : Window d) :=
  Smooth L x ∧ 12 < Junction.bill L x ∧ Junction.bill L x ≤ 18

theorem three (q : Premium L x) : Junction.rigid L x = 3 := by
  obtain ⟨s,e,f⟩ := q
  have r := low_rigid s f e
  have odd := odd_rigid s
  have a := (branches (by omega : Junction.bill L x ≠ 0)).2
  have b := (above e).2
  have l := limited L x
  have m : ties L x ≤ ports L x := by
    apply sumI_mono;intro i
    split <;> split <;> grind
  have := port_count L x
  have := subset L x;omega

noncomputable def target (L : List (Box d)) (x : Window d) :=
  if Premium L x then 1 else 0

noncomputable def visits (L : List (Box d)) (p : Window d) (i : Fin d) :=
  entry L i p * allAt i (target L) p

noncomputable def touch (L : List (Box d)) (p : Window d) := sumI (visits L p)

private theorem bound (h : Double L) (w : Five L) (p : Window d) (i : Fin d) :
    visits L p i ≤ 1 := by
  have le (x) : target L x ≤ receiver L x := by
    by_cases t : Premium L x
    · obtain ⟨n,s⟩ := above t.2.1
      simp [target,t,receiver,n,s]
    simp [target,t]
  unfold visits entry;split
  · rename_i g
    rw [Nat.one_mul,←five_end h w g.2]
    simp only [allAt,sum4,sum3]
    repeat' first | apply Nat.add_le_add | exact le _
  simp

private theorem reach (s : visits L p i = 1) :
    ZeroFour L p ∧ Bridge L i p ∧ ∃ x b c, Arm L p x i b c ∧ Junction.rigid L x = 3 := by
  unfold visits entry at s
  split at s
  case isFalse => omega
  rename_i g
  obtain ⟨v,a⟩ : ∃ v, Premium L (put p i v) := by
    apply Classical.byContradiction;intro no
    have z (v) : ¬ Premium L (put p i v) := fun a => no ⟨v,a⟩
    simp [allAt,sum4,sum3,target,z] at s
  let x := put p i v
  have o : put x i (axis p i) = p := by simp [x,put_twice,put_back]
  have q : Gold L i x := (gold_fixed _ _ _ _).mpr g.2.1
  obtain ⟨b,c,t⟩ := a.1
  have ord : ∀ F : Window d → Nat, allAt i F x =
      F (put x i none) + F x + F (flip b x i) + F (flip c x i) := by
    intro F
    obtain ⟨pb,pc,ne⟩ := t.pair.sides t.cov (step_gold q)
    have e := order _ _ _ pb pc ne (at_side t.pair.2.1 i) (at_side t.pair.2.2.1 i)
      (fun z => F (put x i z))
    rw [put_back] at e;exact e
  have diff : x ≠ p := by
    intro e
    have m : crowd L x = 5 := five t.cap t.five
    rw [e] at m;have := g.1.2.1;omega
  have star : put x i none ≠ p := by
    intro e
    have m := (step_gold q).2
    rw [e] at m;have := g.1.1.1;omega
  have q0 : 1 ≤ allAt i (fun y => if y=p then 1 else 0) x := by
    have line (u : Cut) (F : Window d → Nat) : F (put x i u) ≤ allAt i F x := by
      simp only [allAt,sum4,sum3]
      rcases u with _|d
      · omega
      rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl <;> omega
    simpa [o] using line (axis p i) (fun y => if y=p then 1 else 0)
  rw [ord] at q0
  simp only [diff,star,ite_false,Nat.zero_add] at q0
  refine ⟨g.1,g.2,x,?_⟩
  by_cases h : flip b x i = p
  · exact ⟨b,c,⟨t,q,h,g.1.2.1,g.1.1.1⟩,three a⟩
  have e : flip c x i = p := by
    apply Classical.byContradiction;intro no
    simp [h,no] at q0
  exact ⟨c,b,⟨⟨t.cov,t.cap,t.pair.swap,t.five,t.rc,t.rb,t.qc,t.qb⟩,
    q,e,g.1.2.1,g.1.1.1⟩,three a⟩

theorem unique (h : Double L) (w : Five L) (p : Window d) :
    touch L p ≤ 1 := by
  by_cases e : touch L p = 0
  · omega
  obtain ⟨i,a⟩ := chooseOne (bound h w p) (by unfold touch at e;omega)
  obtain ⟨_,_,_,_,_,u,m⟩ := reach a
  have le (j) : visits L p j ≤ if j=i then 1 else 0 := by
    by_cases t : j=i
    · simp [t,a]
    have z : visits L p j ≠ 1 := by
      intro r
      obtain ⟨_,_,_,_,_,v,n⟩ := reach r
      exact exclusive v u t n m
    have := bound h w p j
    simp [t,show visits L p j = 0 by omega]
  simpa [touch,sumI_delta] using sumI_mono le

def Thin (L : List (Box d)) (p : Window d) :=
  ZeroFour L p ∧ 1 ≤ ports L p ∧ ports L p ≤ 2

def Stiff (L : List (Box d)) (p : Window d) :=
  Thin L p ∧ Front.degree L p + Junction.rigid L p = 4

noncomputable def thin (L : List (Box d)) (p : Window d) :=
  if Thin L p then 1 else 0

noncomputable def stiff (L : List (Box d)) (p : Window d) :=
  if Stiff L p then 1 else 0

theorem thin_cap (h : Double L) (w : Five L) (p : Window d) :
    touch L p ≤ thin L p := by
  by_cases m : touch L p = 0
  · omega
  obtain ⟨i,a⟩ := chooseOne (bound h w p) (by unfold touch at m;omega)
  obtain ⟨s,b,_,_,_,u,r⟩ := reach a
  have l : 1 ≤ ports L p := by
    have t := sumI_ge (fun j => if Bridge L j p then 1 else 0) i
    rw [ite_eq_left b] at t;exact t
  rw [thin,ite_eq_left (show Thin L p from ⟨s,l,u.ports_le r⟩)]
  exact unique h w p

theorem stiff_cap (L : List (Box d)) (p : Window d) :
    3 * thin L p ≤ 3 * stiff L p + Junction.spare L p := by
  by_cases t : Thin L p
  case neg => simp [thin,t]
  have a := t.1.1
  have b := t.1.2.1
  have c := t.1.2.2
  have f := (refunds a).1 b
  have e := a.1
  have u := a.2.2.2
  unfold Junction.bill over at c
  unfold Junction.spare over
  simp only [thin,t,ite_true,stiff,Stiff,e,b,true_and] at c ⊢
  split <;> omega

end Ternary.SurgeLow
