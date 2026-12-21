import Ternary.HubCyclesDef
import Ternary.JunctionSite

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

theorem bridge_iff (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (v : Gold L i x) :
    Bridge L i x ↔ crowd L (flip b x i) ≠ 3 := by
  obtain ⟨pb,pc,ne⟩ := p.sides cov (step_gold v)
  have f (a : Window d → Nat) : allAt i a x =
      a (put x i none) + a x + a (flip b x i) + a (flip c x i) := by
    have e := order _ _ _ pb pc ne (at_side p.2.1 i) (at_side p.2.2.1 i)
      (fun z => a (put x i z))
    rw [put_back] at e; exact e
  have mass (y : Box d) (m : y ∈ atPoint L x) : count L (flip y x i) = 2 := by
    apply positive cov ((fixed L i x _).mpr v.1.1)
    have := Free.Cross.move m i
    unfold Chart.flip at this
    rw [←point_size]; intro h;rw [List.length_eq_zero_iff.mp h] at this;contradiction
  have r := five w n
  have q := profile cov p v r
  rw [Bridge,f,f]
  simp only [quoteAt,steps,(step_gold v).2,p.1,mass b p.2.1,mass c p.2.2.1,r,
    ite_true,show (2:Nat)≠0 by decide,ite_false,v,true_and]
  rcases (show crowd L (flip b x i) = 2 ∧ crowd L (flip c x i) = 4 ∨
      crowd L (flip b x i) = 3 ∧ crowd L (flip c x i) = 3 ∨
      crowd L (flip b x i) = 4 ∧ crowd L (flip c x i) = 2 by omega)
      with ⟨y,z⟩|⟨y,z⟩|⟨y,z⟩ <;> rw [y,z] <;> decide

theorem rigidity (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) : Junction.rigid L x = balanced L x b := by
  apply congrArg sumI
  funext i
  by_cases g : Gold L i x
  · simp [g,bridge_iff cov w p n g]
  simp [g]

theorem extreme (cov : Double L) (w : Five L) (p : Centre L x b c)
    (e : 18 < Junction.bill L x) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c) :
    balanced L x b = 5 ∧ Junction.bill L x = 24 ∧ ∀ i, Gold L i x →
      crowd L (flip b x i) = 3 ∧ crowd L (flip c x i) = 3 := by
  obtain ⟨n,m⟩ := large_full e
  rw [rigidity cov w p n] at m
  have a : ∀ i, (if Gold L i x ∧ crowd L (flip b x i) = 3 then 1 else 0 : Nat) ≤
      g L x i := by intro i;unfold g;split <;> split <;> grind
  have l : balanced L x b ≤ 5 := Nat.le_trans (sumI_mono a) (Nat.le_of_eq n)
  have o := odd cov w p n rb rc qb qc
  have s : balanced L x b = 5 := by omega
  have t := five w n
  refine ⟨s,?_,?_⟩
  · have := (branches (by omega : Junction.bill L x ≠ 0)).2
    have := subset L x
    have := rigidity cov w p n
    have := (site (by unfold Junction.bill at e; omega : over L x ≠ 0)).2
    unfold Junction.bill at *
    omega
  intro i hi
  have u := full_sum a (s.trans n.symm) i
  simp only [hi,g,ite_true,true_and] at u
  have := (profile cov p hi t).1
  split at u <;> omega

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
