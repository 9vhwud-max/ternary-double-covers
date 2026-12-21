import Ternary.SurgeLowSplit

/-! An odd number of switches contradicts the two balanced scores. -/
namespace Ternary.SurgeLow
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Junction PrismLow
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}
variable {i j k l : Fin d} {z p : Window d} {b c e f g a : Box d}


theorem Arm.off (u : Arm L p x i b c) (v : Arm L p z j e f) (ne : i ≠ j)
    (s : serves L k p) (q : Third L x b c k g) (r : Third L z e f k g)
    (a : ¬serves L l p) : vote L (flip b x k) l = vote L (flip e z k) l := by
  have lk : l ≠ k := fun t => a (t.symm ▸ s)
  have li : l ≠ i := fun t => a (t.symm ▸ u.live)
  by_cases h : Gold L l x
  · have m := u.equal_side s q h lk
    have n := v.equal_side s r (u.other v h) lk
    have k := u.equal_side u.live (u.third v ne) h li
    rw [u.atp] at k
    have d := k.mp (by simp [vote,a])
    rw [d] at n
    unfold vote at m n ⊢;grind
  have f : ¬serves L l (flip b x k) := fun c => h (saturated u.frame.cap u.frame.five (u.gold s) c)
  have g : ¬serves L l (flip e z k) := fun c =>
    h (v.other u (saturated v.frame.cap v.frame.five (v.gold s) c))
  simp [vote,f,g]

theorem Arm.parity (u : Arm L p x i b c) (v : Arm L p z j e f) (ne : i ≠ j)
    (s : serves L k p) (ik : i ≠ k) (jk : j ≠ k) :
    (crowd L (flip b x k) + crowd L (flip e z k)) % 2 = 1 := by
  obtain ⟨g,q⟩ := completion u.frame.cov u.frame.pair (step_gold (u.gold s))
  obtain ⟨a,r⟩ := completion v.frame.cov v.frame.pair (step_gold (v.gold s))
  have h := u.common v ne s ik jk q r
  subst a
  let over := fun l => if l=k then 1 else if serves L l p then 0 else vote L (flip b x k) l
  have eq (l) : vote L (flip b x k) l + vote L (flip e z k) l + (if l=k then 1 else 0) =
      vote L p l + 2 * over l := by
    by_cases lk : l=k
    · subst l
      have t : serves L k (flip b x k) := keep (step_gold (u.gold s)).1 _
      have w : serves L k (flip e z k) := keep (step_gold (v.gold s)).1 _
      simp [over,vote,s,t,w]
    by_cases c : serves L l p
    · have t : vote L (flip b x k) l + vote L (flip e z k) l = 1 := by
        by_cases m : i=l
        · have d : j ≠ l := by omega
          rw [Nat.add_comm];exact v.opposite u (Ne.symm ne) s r q c d lk
        exact u.opposite v ne s q r c m lk
      have a : vote L p l = 1 := ite_eq_left c
      simp [a,over,lk,c,t]
    have a : vote L p l = 0 := ite_eq_right c
    have m := u.off v ne s q r c
    simp only [a,over,lk,c,ite_false];omega
  have t := congrArg sumI (funext eq)
  rw [sumI_add,sumI_add,sumI_delta,sumI_add,sumI_mul] at t
  change crowd L (flip b x k) + crowd L (flip e z k) + 1 = crowd L p + 2 * sumI over at t
  rw [u.four] at t
  omega

theorem exclusive (u : Arm L p x i b c) (v : Arm L p z j e f) (ne : i ≠ j)
    (a : Junction.rigid L x = 3) (q : Junction.rigid L z = 3) : False := by
  obtain ⟨k,s,ik,jk⟩ : ∃ k, serves L k p ∧ i ≠ k ∧ j ≠ k := by
    apply Classical.byContradiction;intro no
    have le (k) : vote L p k ≤ (if k=i then 1 else 0) + (if k=j then 1 else 0) := by
      by_cases t : serves L k p
      · have h : k=i ∨ k=j := by grind
        simp only [vote,t,ite_true];split <;> split <;> omega
      simp [vote,t]
    have t := sumI_mono le
    rw [sumI_add,sumI_delta,sumI_delta] at t
    have : crowd L p ≤ 2 := t
    have := u.four;omega
  have t := u.parity v ne s ik jk
  rw [u.balanced v ne a s ik jk,v.balanced u (Ne.symm ne) q s jk ik] at t
  omega

end Ternary.SurgeLow
