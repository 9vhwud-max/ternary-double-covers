import Ternary.SurgeLow

/-! The common arm forces two different completions to be the same box. -/
namespace Ternary.SurgeLow
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Junction PrismLow
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}
variable {i j k l : Fin d} {z p : Window d} {b c e f g a : Box d}


theorem Arm.balanced (u : Arm L p x i b c) (v : Arm L p z j e f)
    (ne : i ≠ j) (r : Junction.rigid L x = 3) (s : serves L k p)
    (ik : i ≠ k) (jk : j ≠ k) : crowd L (flip b x k) = 3 := by
  let M := fun l => if Gold L l x ∧ crowd L (flip b x l) = 3 then 1 else 0
  have t := u.frame
  have mass : sumI M = 3 := by
    rw [rigidity t.cov t.cap t.pair t.five] at r;exact r
  have h (l) : M l + (if l=i then 1 else 0) + (if l=j then 1 else 0) ≤ HubBox.g L x l := by
    by_cases a : l=i
    · simp [a,M,HubBox.g,u.edge,u.atp,u.four,ne]
    by_cases q : l=j
    · simp [q,M,HubBox.g,u.gold v.live,u.second v ne,Ne.symm ne]
    simp only [a,q,ite_false,HubBox.g,M]
    split <;> split <;> grind
  have m := full_sum h (by
    rw [sumI_add,sumI_add,sumI_delta,sumI_delta,mass,show sumI (HubBox.g L x) = 5 from t.five]) k
  simp only [M,HubBox.g,u.gold s,ite_true,true_and,Ne.symm ik,Ne.symm jk,ite_false] at m
  split at m <;> omega

private theorem move (m : a ∈ atPoint L p) (t : axis a k = axis b k) :
    a ∈ atPoint L (flip b p k) := by
  have q := Free.Cross.move m k
  unfold Chart.flip at *
  rw [t] at q
  exact q

theorem Arm.corner (u : Arm L p x i b c) (s : serves L k p) (ik : i ≠ k)
    (a : Third L x b c k g) : g ∈ atPoint L (flip b p k) := by
  have t := u.frame
  have v := alternate t.cov t.cap t.pair t.five t.rb t.rc (u.gold s) i
  have e : serves L i (flip c x k) := by
    apply Classical.byContradiction;intro no
    simp [vote,u.reverse s ik,HubBox.g,u.edge,no,ik] at v
  have m := ((carriers t.cov t.cap t.pair t.five t.rb t.rc (u.gold s) a u.edge).2 ik).2.mpr e
  rw [←u.atp,flip_comm]
  exact move a.2.2.1 m

theorem Arm.common (u : Arm L p x i b c) (v : Arm L p z j e f) (ne : i ≠ j)
    (s : serves L k p) (ik : i ≠ k) (jk : j ≠ k)
    (q : Third L x b c k g) (r : Third L z e f k a) : g = a := by
  have t := v.frame
  have m := u.corner s ik q
  have n : a ∈ atPoint L (flip b p k) := by
    rw [←v.atp]
    have h := HubBox.mixed (K:=fun _ => 1) (by intro _ _ _ _;rfl)
      t.cov t.cap t.pair t.five t.rb t.rc t.qb t.qc v.edge (v.gold s) jk
      (by rw [v.atp];exact s) (v.third u (Ne.symm ne)) r
    have z := h.2.2.2.2.2.1
    unfold Chart.flip at z ⊢
    rwa [v.side u (Ne.symm ne) s jk]
  have d := Free.Cross.move u.here k
  have l := u.frame.qb i k u.edge (u.gold s) ik
  rw [u.atp] at l
  have pos : count L (flip b p k) ≠ 0 := by
    rw [←point_size];intro h;rw [List.length_eq_zero_iff.mp h] at d;contradiction
  have par : count L (flip b p k) % 4 + 2*carry L (flip b p k) = 2 := carry_formula t.cov _
  obtain ⟨_,_,row⟩ := two (by omega : count L (flip b p k) = 2)
  have one := q.1
  have two := apart t.pair (v.third u (Ne.symm ne)) r jk
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at d m n
  grind

theorem Arm.equal_side (u : Arm L p x i b c) (s : serves L k p)
    (q : Third L x b c k g) (lq : Gold L l x) (lk : l ≠ k) :
    vote L (flip b x k) l = 0 ↔ axis g l = axis b l := by
  have t := u.frame
  have m := ((carriers t.cov t.cap t.pair t.five t.rb t.rc (u.gold s) q lq).2 lk).2
  have v := alternate t.cov t.cap t.pair t.five t.rb t.rc (u.gold s) l
  simp only [vote,HubBox.g,lq,ite_true,lk,ite_false] at v ⊢
  grind

theorem Arm.opposite (u : Arm L p x i b c) (v : Arm L p z j e f) (ne : i ≠ j)
    (s : serves L k p) (q : Third L x b c k g) (r : Third L z e f k g)
    (a : serves L l p) (il : i ≠ l) (lk : l ≠ k) :
    vote L (flip b x k) l + vote L (flip e z k) l = 1 := by
  have t := u.frame
  have m := ((carriers t.cov t.cap t.pair t.five t.rb t.rc (u.gold s) q (u.gold a)).2 lk).1
  have h := v.equal_side s r (v.gold a) lk
  rw [u.side v ne a il] at h
  unfold vote at *
  grind

end Ternary.SurgeLow
