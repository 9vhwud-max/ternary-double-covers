import Ternary.ReuseFanBudget
import Ternary.LineEnergy

/-! Completion resources: count the reuse of one physical box by
all charged windows, on every axis and in every at-risk island. -/
namespace Ternary.Active.Refine.Foot.Offset.Carrier.FF
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}
  {K : Window d → Nat}

variable {b : Box d} {B : List (Box d)}

def Issued (L : List (Box d)) (i : Fin d) (x : Window d) : Prop :=
  atRisk L x = 1 ∧ load L x ≠ 0 ∧ primary L x i ≠ 0

def Use (L : List (Box d)) (b : Box d) (i : Fin d) (x : Window d) : Prop :=
  Issued L i x ∧ b ∈ carriers L i x ∧ oddHit x b = 0

def Covers (L B : List (Box d)) : Prop :=
  ∀ i x, Issued L i x → ∃ b ∈ B, Use L b i x

noncomputable def used (L : List (Box d)) (b : Box d) (i : Fin d) (x : Window d) :=
  if Use L b i x then 1 else 0

theorem site (u : Issued L i x) :
    serves L i x ∧ count L (put x i none) = 0 ∧ crowd L (put x i none) = 1 := by
  have v := u.2.2
  unfold primary vote at v
  split at v
  · split at v <;> simp_all
  contradiction

theorem covers (cov : Double L) (w : Five L) : Covers L L := by
  intro i x u
  obtain ⟨t,m,e⟩ := third cov (site u).1 (size_spec w u.2.1).1
  exact ⟨t,(List.mem_filter.mp m).1,u,m,e⟩

theorem unique_axis {j : Fin d} (u : Use L b i x) (v : Use L b j x) : i = j := by
  apply Classical.byContradiction; intro n
  have e := in_line (List.mem_filter.mp v.2.1).2 (axis x j)
  rw [put_back,v.2.2,transverse u.2.1 n] at e; contradiction

private theorem hit2 (m : b ∈ carriers L i x) :
    allAt i (fun y => oddHit y b) x = 2 := by
  have s (t : Side) : sum4 (edge t) = 2 := by
    cases t <;> rename_i a <;> revert a <;> decide
  unfold allAt
  simp only [in_line (List.mem_filter.mp m).2]
  exact s _

private theorem each_line (w : Five L) (u : Use L b i x) :
    allAt i (used L b i) x ≤ 1 := by
  have pair (v) : used L b i (put x i v) + oddHit (put x i v) b ≤ 1 := by
    unfold used
    split
    · rename_i t; rw [t.2.2]; omega
    unfold oddHit; omega
  have z := (site u.1).2.1
  have star : used L b i (put x i none) = 0 := ite_eq_right (fun t => by
    have := (size_spec w t.1.2.1).1; omega)
  have h := Corner.absent (List.mem_filter.mp u.2.1).1 z
  have a := pair (some 0); have c := pair (some 1); have e := pair (some 2)
  have p := hit2 u.2.1
  simp only [allAt,sum4,sum3] at p ⊢
  omega

theorem once (w : Five L) (i : Fin d) (b : Box d) (x : Window d) :
    allAt i (used L b i) x ≤ 1 := by
  by_cases n : ∃ v, Use L b i (put x i v)
  · obtain ⟨v,u⟩ := n
    simpa only [allAt,put_twice] using each_line w u
  have e (v) : used L b i (put x i v) = 0 := ite_eq_right (fun u => n ⟨v,u⟩)
  simp [allAt,sum4,sum3,e]

noncomputable def fee (L : List (Box d)) (b : Box d) (i : Fin d) (x : Window d) :=
  oddHit x b * (if pairs b ≤ 2 then 4 * isPair (axis b i)
    else (7 - crowd L x) * vote L x i)

theorem receive (w : Five L) (u : Use L b i x) :
    3 + crowd L x ≤ allAt i (fee L b i) x := by
  obtain ⟨s,z,l⟩ := site u.1
  have c := cap w x
  have p := hit2 u.2.1
  by_cases h : pairs b ≤ 2
  · have k := side z u.2.1
    simp only [allAt,sum4,sum3,fee,h,ite_true,k,Nat.mul_one] at p ⊢
    omega
  have a := joint_count (keep s none)
  have q := Refine.pressure (put x i none) (keep s none) z
  simp only [allAt,put_twice] at q
  have r : allAt i (crowd L) x ≤ 12 := by have := w i; unfold allAt; omega
  have f (v) : 7 * oddHit (put x i v) b +
      (if v = axis x i then crowd L x else 0) ≤
      fee L b i (put x i v) + crowd L (put x i v) := by
    have t : vote L (put x i v) i = 1 := ite_eq_left (keep s v)
    simp only [fee,h,ite_false,t,Nat.mul_one]
    split
    · rename_i e; rw [e,put_back,u.2.2]; simp
    have e : oddHit (put x i v) b = 0 ∨ oddHit (put x i v) b = 1 := by
      unfold oddHit; omega
    rcases e with e|e <;> rw [e] <;> simp <;> omega
  have nz : axis x i ≠ none := by
    intro e
    rw [←e,put_back] at z
    have := (size_spec w u.1.2.1).1; omega
  have t : sum3 (fun v => if some v = axis x i then crowd L x else 0) = crowd L x := by
    cases g : axis x i with
    | none => contradiction
    | some v =>
      have a : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases a with e|e|e <;> simp [e,sum3]
  have a0 := f (some 0); have a1 := f (some 1); have a2 := f (some 2)
  have e := Corner.absent (List.mem_filter.mp u.2.1).1 z
  simp only [allAt,sum4,sum3] at p r t ⊢
  omega

def capacity (b : Box d) := min 3 (pairs b)

private theorem flow (w : Five L) (b : Box d) (x : Window d) :
    sumI (fun i => fee L b i x) ≤ 4 * capacity b * oddHit x b := by
  by_cases h : pairs b ≤ 2
  · simp only [fee,h,ite_true,sumI_mul,sumI_pairs,capacity,Nat.min_eq_right (show pairs b ≤ 3 by omega)]
    exact Nat.le_of_eq (Nat.mul_comm _ _)
  simp only [fee,h,ite_false,sumI_mul,capacity,Nat.min_eq_left (show 3 ≤ pairs b by omega)]
  rw [Nat.mul_comm (4*3)]
  apply Nat.mul_le_mul_left
  change (7-crowd L x)*crowd L x ≤ 4*3
  have t := cap w x
  have p : crowd L x = 0 ∨ crowd L x = 1 ∨ crowd L x = 2 ∨ crowd L x = 3 ∨
      crowd L x = 4 ∨ crowd L x = 5 := by omega
  rcases p with e|e|e|e|e|e <;> rw [e] <;> decide

noncomputable def cost (L : List (Box d)) (b : Box d) (i : Fin d) (x : Window d) :=
  used L b i x * (3 + crowd L x)

theorem per_box (w : Five L) (b : Box d) :
    census 1 1 (fun x => sumI (fun i => cost L b i x)) ≤ 4*capacity b*2^d := by
  have row (i : Fin d) : census 1 1 (cost L b i) ≤ census 1 1 (fee L b i) := by
    have f (x) : cost L b i x ≤ used L b i x * allAt i (fee L b i) x := by
      by_cases u : Use L b i x
      · exact Nat.mul_le_mul_left _ (receive w u)
      simp [cost,used,u]
    have a := census_mono 1 1 f
    rw [line_swap] at a
    apply Nat.le_trans a
    apply census_mono
    intro x
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (fee L b i x) (once w i b x)
  have a := sumI_mono row
  rw [←census_sumI 1 1 (cost L b),←census_sumI 1 1 (fee L b)] at a
  have c := census_mono 1 1 (flow w b)
  rw [census_mul,odd_count] at c
  exact Nat.le_trans a c

theorem uses (w : Five L) (b : Box d) :
    7*census 1 1 (fun x => sumI (fun i => used L b i x)) ≤ 4*capacity b*2^d := by
  rw [←census_mul]
  apply Nat.le_trans _ (per_box w b)
  apply census_mono; intro x
  rw [←sumI_mul]
  apply sumI_mono; intro i
  by_cases u : Use L b i x
  · have := (size_spec w u.1.2.1).2.1
    unfold cost; rw [Nat.mul_comm 7]; apply Nat.mul_le_mul_left; omega
  simp [cost,used,u]

end Ternary.Active.Refine.Foot.Offset.Carrier.FF
