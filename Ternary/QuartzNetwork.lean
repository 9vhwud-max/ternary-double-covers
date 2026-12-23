import Ternary.QuartzParity

/-! Each empty window with a nonzero half-trace yields at least
one three-spoke line. At a spoke with n marked occurrences, at
least n-1 edges split the two occupied pair classes. -/
namespace Ternary.Quartz
open Lower Chart SupportCode Active Active.Refine Active.Refine.Foot
open Active.Refine.Foot.Offset Active.Refine.Foot.Offset.Carrier
open Beacon
set_option maxHeartbeats 2600000
variable {d : Nat} {A : List (Box d)} {x : Window d} {i : Fin d}

def source (A : List (Box d)) (i : Fin d) (x : Window d) :=
  if axis x i = none ∧ field A i x % 2=1 ∧ count A x=0 then 1 else 0

def spoke (A : List (Box d)) (x : Window d) (i : Fin d) :=
  if axis x i ≠ none ∧ field A i x % 2=1 ∧ count A (put x i none)=0 then 1 else 0

def pressure (A : List (Box d)) (x : Window d) := sumI (spoke A x)

def span (b c : Box d) := sumI fun i => diff (axis b i) (axis c i)

theorem transfer (A : List (Box d)) (i : Fin d) :
    3*census 1 1 (source A i) = census 1 1 (fun x => spoke A x i) := by
  have p (x : Window d) :
      source A i x * allAt i (fun y => spoke A y i) x = 3*source A i x := by
    by_cases z : axis x i = none ∧ field A i x % 2=1 ∧ count A x=0
    · have u : count A (put x i none)=0 := by rw [←z.1,put_back,z.2.2]
      simp [source,z,allAt,sum4,sum3,spoke,axis_put_self,field_self,put_twice,u]
    simp [source,z]
  have q (x : Window d) : spoke A x i * allAt i (source A i) x = spoke A x i := by
    unfold spoke;split
    · next z => simp [allAt,sum4,sum3,source,axis_put_self,field_self,z.2.1,z.2.2]
    simp
  simpa only [p,q,census_mul] using line_swap i (source A i) (fun x => spoke A x i)

def budget (A : List (Box d)) (x : Window d) :=
  count A x + 2*(if count A x=0 then CometCore.bit A x else 0)

def booked (A : List (Box d)) := census 1 1 (budget A)

theorem dominates (p : FlareCut.Balanced A) (x : Window d) :
    2*NovaCover.mark A x ≤ budget A x := by
  have := even p x
  unfold budget NovaCover.mark;split <;> omega

theorem massBound (p : FlareCut.Balanced A) :
    3*booked A ≤ 3*(2^d*A.length) + 2*census 1 1 (pressure A) := by
  have e (x : Window d) :
      budget A x ≤ count A x + 2*sumI (fun j => source A j x) := by
    by_cases z : count A x=0
    · rw [budget,ite_eq_left z]
      by_cases y : CometCore.bit A x=0
      · omega
      obtain ⟨j,u,w⟩ := origin z y
      have h := sumI_ge (fun i => source A i x) j
      rw [show source A j x=1 by simp [source,u,w,z]] at h
      unfold CometCore.bit;omega
    have := even p x
    rw [budget,ite_eq_right z];omega
  have t := census_mono 1 1 e
  rw [census_add,census_count,census_mul,census_sumI 1 1 (source A)] at t
  unfold pressure booked
  rw [census_sumI 1 1 (fun i x => spoke A x i)]
  simp only [←transfer,sumI_mul]
  omega

theorem splitEdge (p : FlareCut.Balanced A) (x : Window d) (i : Fin d) :
    ((atPoint A x).length-1) * spoke A x i ≤
    duos (atPoint A x) (fun b c => diff (axis b i) (axis c i)) := by
  unfold spoke;split
  · next h =>
    obtain ⟨b,m,c,n,u⟩ := witnesses p h.2.1 h.2.2 h.1
    have sideOf (r) (v : r ∈ atPoint A x) : isPair (axis r i) = 1 := by
      obtain ⟨a,q⟩ := Carrier.marked.mp v
      exact Carrier.side h.2.2 (carried (u:=axis x i) a (by rw [put_back,q]))
    refine crossing _ (fun y => axis y i=axis b i) _ _ ⟨b,m,rfl⟩ ⟨c,n,Ne.symm u⟩ ?_
    intro r gr s gs cut
    have ne : axis r i ≠ axis s i := fun eq => cut (by rw [eq])
    have y := sideOf r gr;have w := sideOf s gs
    cases vr : axis r i <;> cases vs : axis s i <;>
      simp [vr,vs,isPair,diff] at y w ne ⊢ <;> grind
  simp

theorem flow (p : FlareCut.Balanced A) (x : Window d) :
    (count A x-1) * pressure A x ≤ duos (atPoint A x) span := by
  have h := sumI_mono (splitEdge p x)
  rw [sumI_mul,point_size] at h
  apply Nat.le_trans h
  generalize atPoint A x = U
  induction U with
  | nil => simp [duos,sumI_zero]
  | cons b U ih =>
    simp only [duos,sumI_add,sumI_swap]
    exact Nat.add_le_add (Nat.le_refl _) ih

theorem silent (p : FlareCut.Balanced A) (z : count A x = 0) : pressure A x = 0 := by
  have t (i : Fin d) : spoke A x i=0 := by
    unfold spoke;split
    · next h =>
      obtain ⟨b,m,_⟩ := witnesses p h.2.1 h.2.2 h.1
      rw [List.length_eq_zero_iff.mp ((point_size A x).trans z)] at m
      contradiction
    rfl
  rw [pressure,show spoke A x=(fun _ => 0) from funext t,sumI_zero]

end Ternary.Quartz
