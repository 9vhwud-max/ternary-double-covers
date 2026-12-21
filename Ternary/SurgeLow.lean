import Ternary.PrismLowFinal

/-! At a shared arm, one five-centre is a mixed corner of the other. -/
namespace Ternary.SurgeLow
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Junction PrismLow
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}
variable {i j k l : Fin d} {z p : Window d} {b c e f g a : Box d}


structure Arm (L : List (Box d)) (p x : Window d) (i : Fin d) (b c : Box d) : Prop where
  frame : Frame L x b c
  edge : Gold L i x
  atp : flip b x i = p
  four : crowd L p = 4
  light : count L p = 2

theorem Arm.live (u : Arm L p x i b c) : serves L i p := by
  rw [←u.atp];exact keep (step_gold u.edge).1 _

theorem Arm.here (u : Arm L p x i b c) : b ∈ atPoint L p := by
  rw [←u.atp];exact Free.Cross.move u.frame.pair.2.1 i

theorem Arm.gold (u : Arm L p x i b c) (s : serves L k p) : Gold L k x := by
  apply saturated u.frame.cap u.frame.five u.edge (b:=b);rwa [u.atp]

theorem Arm.all (u : Arm L p x i b c) (s : serves L k p) :
    HubBox.g L x = component L k := by
  have a := u.gold s
  have le (j) : HubBox.g L x j ≤ component L k j := by
    by_cases q : Gold L j x
    · simp [HubBox.g,q,component,linked (step_gold a).1 (step_gold q).1]
    simp [HubBox.g,q]
  have t : sumI (HubBox.g L x) = 5 := u.frame.five
  exact funext (full_sum le (Nat.le_antisymm (sumI_mono le) (by have := u.frame.cap k;omega)))

theorem Arm.other (u : Arm L p x i b c) (v : Arm L p z j e f) (s : Gold L k x) :
    Gold L k z := by
  have h : HubBox.g L z k = 1 := by
    rw [v.all u.live,←u.all u.live];simp [HubBox.g,s]
  unfold HubBox.g at h;split at h <;> first | assumption | contradiction

theorem Arm.third (u : Arm L p x i b c) (v : Arm L p z j e f) (ne : i ≠ j) :
    Third L x b c i e := by
  have t := u.frame
  obtain ⟨h,m⟩ := completion t.cov t.pair (step_gold u.edge)
  have a : b ≠ e := by
    intro eq;subst e
    exact incompatible t u.edge (u.gold v.live) (v.gold u.live) v.edge ne
      (u.atp.trans v.atp.symm)
  have s := m.2.2.1
  rw [u.atp] at s
  have r := u.here
  have q := v.here
  have d := m.1
  obtain ⟨_,_,row⟩ := two u.light
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at s r q
  have : h=e := by grind
  rwa [←this]

theorem Arm.side (u : Arm L p x i b c) (v : Arm L p z j e f) (ne : i ≠ j)
    (s : serves L k p) (ik : i ≠ k) : axis e k = axis c k := by
  have t := u.frame
  have m := s
  rw [←u.atp] at m
  exact forced t.cov t.pair u.edge.1.1 (step_gold (u.gold s)) (u.third v ne) ik
    (t.rb i u.edge k m)

theorem Arm.reverse (u : Arm L p x i b c) (s : serves L k p) (ik : i ≠ k) :
    ¬serves L i (flip b x k) := by
  have t := u.frame
  have a := tournament t.cov t.cap t.pair t.five t.rb t.rc t.qb t.qc
    u.edge (u.gold s) ik
  intro q; simp [u.atp,vote,s,q] at a

theorem Arm.mixed (u : Arm L p x i b c) (v : Arm L p z j e f) (ne : i ≠ j) :
    flip c (flip b x i) j = z := by
  have h := u.side v ne v.live ne
  rw [u.atp]
  have x : flip e p j = z := by rw [←v.atp,flip_back]
  unfold Chart.flip at x ⊢
  rwa [←h]

theorem Arm.second (u : Arm L p x i b c) (v : Arm L p z j e f) (ne : i ≠ j) :
    crowd L (flip b x j) = 2 := by
  have t := u.frame
  have a := u.gold v.live
  obtain ⟨m,h⟩ := completion t.cov t.pair (step_gold a)
  have w := HubBox.mixed (K:=fun _ => 1) (by intro _ _ _ _;rfl)
    t.cov t.cap t.pair t.five t.rb t.rc t.qb t.qc u.edge a ne
    (by rw [u.atp];exact v.live) (u.third v ne) h
  have r := w.2.2.2.2.2.2
  rw [u.mixed v ne] at r
  have all (k) (g : Gold L k x) := (step_gold (u.other v g)).1
  have line (k) : vote L p k + vote L (flip b x j) k =
      HubBox.g L x k + (if k=j then 1 else 0) := by
    by_cases e : k=i
    · subst k; simp [vote,u.live,u.reverse v.live ne,HubBox.g,u.edge,ne]
    by_cases d : k=j
    · subst k
      have m : serves L j (flip b x j) := keep (step_gold a).1 _
      simp [vote,v.live,m,HubBox.g,a]
    by_cases l : Gold L k x
    · have z := r v.frame.pair.1 k e d l (all k l)
      rw [u.atp] at z;simpa [HubBox.g,l,d] using z
    have m : ¬ serves L k p := fun s => l (u.gold s)
    have n : ¬ serves L k (flip b x j) := fun s => l (saturated t.cap t.five a s)
    simp [vote,m,n,HubBox.g,l,d]
  have q := congrArg sumI (funext line)
  rw [sumI_add,sumI_add,sumI_delta] at q
  change crowd L p + crowd L (flip b x j) = _ at q
  rw [u.four,show sumI (HubBox.g L x) = 5 from t.five] at q
  omega

end Ternary.SurgeLow
