import Ternary.StreamNetwork
import Ternary.DualInventory

/-! All odd directions with a star hole, irrespective of ranks or
component sizes. Pair completions also exist at heavy windows. -/
namespace Ternary.Active.Refine.Foot.Offset.Free
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d} {b c : Box d}

noncomputable def bit (L : List (Box d)) (x : Window d) (i : Fin d) :=
  if field L i x % 2 = 1 ∧ count L (put x i none) = 0 ∧ count L x ≠ 0 then 1 else 0

noncomputable def deg (L : List (Box d)) (x : Window d) := sumI (bit L x)

noncomputable def seed (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if axis x i = none ∧ field L i x % 2 = 1 ∧ count L x = 0 then 1 else 0

theorem weighted (cov : Double L) (i : Fin d) (K : Window d → Nat) :
    3 * subtotal K (seed L i) = census 1 1 (fun x => bit L x i * K (put x i none)) := by
  have src (x) : seed L i x * allAt i (fun y => bit L y i) x = 3 * seed L i x := by
    unfold seed
    split
    · rename_i t
      obtain ⟨a,o,z⟩ := t
      have h : count L (put x i none) = 0 := by rw [←a,put_back,z]
      have b := odd_unique cov i x o
      have e (v) : bit L (put x i v) i + emptyAt L (put x i v) = 1 := by
        by_cases q : count L (put x i v) = 0 <;> simp [bit,emptyAt,field_self,put_twice,o,h,q]
      have e0 := e (some 0); have e1 := e (some 1); have e2 := e (some 2)
      have n : emptyAt L (put x i none) = 1 := by simp [emptyAt,h]
      have f : bit L (put x i none) i = 0 := by simp [bit,h]
      simp only [allAt,sum4,sum3,Nat.one_mul] at b ⊢
      omega
    simp
  have f (x) : K x * seed L i x * allAt i (fun y => bit L y i) x = 3 * (K x * seed L i x) := by
    rw [Nat.mul_assoc,src,Nat.mul_left_comm]
  have dst (x) : bit L x i * allAt i (fun y => K y * seed L i y) x =
      bit L x i * K (put x i none) := by
    unfold bit
    split
    · rename_i t
      simp [allAt,sum4,sum3,seed,axis_put_self,field_self,t.1,t.2.1]
    simp
  have e := line_swap i (fun y => K y * seed L i y) (fun x => bit L x i)
  simpa only [f,dst,census_mul,subtotal] using e

private theorem tripled (cov : Double L) (i : Fin d) :
    3 * census 1 1 (seed L i) = census 1 1 (fun x => bit L x i) := by
  simpa only [subtotal,Nat.one_mul,Nat.mul_one] using weighted cov i (fun _ => 1)

noncomputable def roots (L : List (Box d)) (x : Window d) := sumI (fun i => seed L i x)

theorem exact_count (cov : Double L) : 3 * census 1 1 (roots L) = census 1 1 (deg L) := by
  unfold roots deg
  rw [census_sumI 1 1 (seed L),census_sumI 1 1 (fun i x => bit L x i),←sumI_mul]
  exact congrArg sumI (funext (tripled cov))

theorem cover (cov : Double L) : 3 * holes L ≤ census 1 1 (deg L) := by
  rw [←exact_count cov]
  apply Nat.mul_le_mul_left
  apply census_mono; intro x
  by_cases z : count L x = 0
  · obtain ⟨i,a,p⟩ := Cascade.starred cov z
    apply Nat.le_trans _ (sumI_ge (fun j => seed L j x) i)
    simp [emptyAt,z,seed,a,p]
  simp [emptyAt,z]

open Carrier

private theorem anchor {t : Box d} (i : Fin d) (m : t ∈ atPoint L x) :
    t ∈ carriers L i x := by
  obtain ⟨u,e⟩ := Carrier.marked.mp m
  exact carried (u:=axis x i) u (by rw [put_back,e])

/-- The line has odd carrier count; the marked count is even, including at heavy windows. -/
theorem third (cov : Double L) (p : field L i x % 2 = 1) :
    ∃ t ∈ carriers L i x, oddHit x t = 0 := by
  apply Classical.byContradiction; intro no
  have e : carriers L i x = atPoint L x := by
    have same (M : List (Box d)) (sub : ∀ t ∈ M, t ∈ L) :
        carriers M i x = atPoint M x := by
      induction M with
      | nil => rfl
      | cons t M ih =>
        have m := sub t (by simp)
        have row := ih (fun v k => sub v (List.mem_cons_of_mem _ k))
        have iff : meets i x t = true ↔ oddHit x t = 1 := by
          constructor
          · intro a
            have nz : oddHit x t ≠ 0 := fun z => no ⟨t,List.mem_filter.mpr ⟨m,a⟩,z⟩
            unfold oddHit at *; omega
          intro a
          exact (List.mem_filter.mp (anchor i (Carrier.marked.mpr ⟨m,a⟩))).2
        unfold carriers atPoint at *
        simp only [List.filter_cons,iff,decide_eq_true_eq,row]
    exact same L (fun _ a => a)
  have h := Corner.line_mod cov x i
  have n := (on_line cov i x (axis x i)).2
  rw [put_back] at n
  rw [p,carrier_sum,e,point_size] at h
  omega

theorem complete (cov : Double L) (p : bit L x i ≠ 0)
    (a : b ∈ Carrier.atPoint L x) (g : c ∈ Carrier.atPoint L x) :
    Carrier.Common L i x b c := by
  have h : field L i x % 2 = 1 ∧ count L (put x i none) = 0 ∧ count L x ≠ 0 := by
    unfold bit at p; split at p <;> simp_all
  obtain ⟨t,m,e⟩ := Free.third cov h.1
  have q := in_line (List.mem_filter.mp m).2 (axis x i)
  rw [put_back,e] at q
  exact ⟨side h.2.1 (anchor i a),side h.2.1 (anchor i g),
    t,(List.mem_filter.mp m).1,side h.2.1 m,q.symm,fun j ne => transverse m ne⟩

end Ternary.Active.Refine.Foot.Offset.Free
