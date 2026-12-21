import Ternary.SurgeLowParity

/-! All other bridges at this arm, not just those used by smooth centres,
must come from unbalanced axes at the original centre. -/
namespace Ternary.SurgeLow
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Junction PrismLow
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}
variable {i j k l : Fin d} {z p : Window d} {b c e f g a : Box d}


theorem Arm.full (u : Arm L p x i b c) (s : serves L j p)
    (sz : serves L j z) (t : crowd L z = 5) {k : Fin d} (m : Gold L k x) :
    serves L k z := by
  have le (r) : vote L z r ≤ component L j r := by
    by_cases q : serves L r z
    · simp [vote,q,component,linked sz q]
    simp [vote,q]
  have e : vote L z k = component L j k := full_sum le
    (Nat.le_antisymm (sumI_mono le) (by
      change sumI (component L j) ≤ crowd L z
      rw [t];exact u.frame.cap j)) k
  rw [←u.all s] at e
  simp [vote,HubBox.g,m] at e;exact e

theorem Arm.foreign (u : Arm L p x i b c) (ne : i ≠ j) (d : Bridge L j p) :
    crowd L (flip b x j) = 2 := by
  have t := u.frame
  have s := (step_gold d.1).1
  have a := u.gold s
  obtain ⟨m,h⟩ := completion t.cov t.pair (step_gold a)
  obtain ⟨d',r⟩ := completion t.cov t.pair (step_gold u.edge)
  have ct : Centre L p b d' := ⟨u.light,u.here,by rw [←u.atp];exact r.2.2.1,r.1.symm⟩
  obtain ⟨pb,pd,bd⟩ := ct.sides t.cov (step_gold d.1)
  have sides := forced t.cov t.pair u.edge.1.1 (step_gold a) r ne
    (t.rb i u.edge j (by rw [u.atp];exact s))
  have no : receiver L (flip b p j) = 0 := by
    by_cases n : crowd L (flip b p j) = 5
    · have v := u.full s (keep s (switch (axis b j) (axis p j))) n u.edge
      change serves L i (flip b p j) at v
      have q : flip b (flip b p j) i = flip b x j := by
        rw [flip_comm,←u.atp,flip_back]
      have o : serves L i (flip b (flip b p j) i) := keep v _
      rw [q] at o;exact False.elim (u.reverse s ne o)
    simp [receiver,n]
  have line := order _ _ _ pb pd bd (at_side ct.2.1 j) (at_side ct.2.2.1 j)
    (fun z => receiver L (put p j z))
  change allAt j (receiver L) p = _ at line
  rw [five_end t.cov t.cap d,put_back,sides] at line
  change 1 = receiver L (put p j none) + receiver L p + receiver L (flip b p j) +
    receiver L (flip c p j) at line
  have y : receiver L (put p j none) = 0 := ite_eq_left (step_gold d.1).2
  have v : receiver L p = 0 := by simp [receiver,u.four]
  rw [no,y,v] at line
  have high : crowd L (flip c p j) = 5 := by
    unfold receiver at line;split at line <;> (try split at line) <;> omega
  have b0 : count L (flip c p j) ≠ 0 := by
    intro q;simp [receiver,q] at line
  have light := Front.positive t.cov ((Front.fixed L j p _).mpr d.1.1.1) b0
  have w := HubBox.mixed (K:=fun _ => 1) (by intro _ _ _ _;rfl)
    t.cov t.cap t.pair t.five t.rb t.rc t.qb t.qc u.edge a ne
    (by rw [u.atp];exact s) r h
  have l := w.2.2.2.2.2.2
  rw [u.atp] at l
  have all (k) (g : Gold L k x) := u.full s (keep s _) high g
  have eq (k) : vote L p k + vote L (flip b x j) k =
      HubBox.g L x k + (if k=j then 1 else 0) := by
    by_cases e : k=i
    · subst k; simp [vote,u.live,u.reverse s ne,HubBox.g,u.edge,ne]
    by_cases z : k=j
    · subst k
      have m : serves L j (flip b x j) := keep (step_gold a).1 _
      simp [vote,s,m,HubBox.g,a]
    by_cases m : Gold L k x
    · have q := l light k e z m (all k m)
      simpa [HubBox.g,m,z] using q
    have n : ¬ serves L k p := fun s => m (u.gold s)
    have v : ¬ serves L k (flip b x j) := fun s => m (saturated t.cap t.five a s)
    simp [vote,n,v,HubBox.g,m,z]
  have q := congrArg sumI (funext eq)
  rw [sumI_add,sumI_add,sumI_delta] at q
  change crowd L p + crowd L (flip b x j) = _ at q
  rw [u.four,show sumI (HubBox.g L x) = 5 from t.five] at q
  omega

theorem Arm.ports_le (u : Arm L p x i b c) (r : Junction.rigid L x = 3) :
    ports L p ≤ 2 := by
  have t := u.frame
  rw [rigidity t.cov t.cap t.pair t.five] at r
  have le (j) : (if Bridge L j p then 1 else 0) +
      (if Gold L j x ∧ crowd L (flip b x j) = 3 then 1 else 0) ≤ HubBox.g L x j := by
    by_cases q : Bridge L j p
    · have a := u.gold (step_gold q.1).1
      by_cases z : i=j
      · subst j;simp [HubBox.g,a,u.atp,u.four,q]
      simp [HubBox.g,a,u.foreign z q,q]
    simp only [q,ite_false,Nat.zero_add,HubBox.g];split <;> split <;> grind
  have f := sumI_mono le
  rw [sumI_add,show sumI (HubBox.g L x) = 5 from t.five] at f
  change ports L p + HubBox.balanced L x b ≤ 5 at f
  omega

end Ternary.SurgeLow
