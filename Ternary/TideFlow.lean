import Ternary.Sail

/-! The even source test sees only odd-star neighbours. All weights
are doubled: test = 2 on even windows, dark = 2 on odd ones. -/
namespace Ternary.Tide
open Lower Chart DawnMix SupportCode Active Active.Refine Active.Refine.Foot
open Active.Refine.Foot.Offset Active.Refine.Foot.Offset.Carrier
open Beacon CometInd NovaDistance Quartz
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box d)} {x : Window d} {b c : Box d}

def dark (x : Window d) := 2-test x

theorem sum (x : Window d) : test x + dark x=2 := by
  rcases binary x with e|e <;> unfold dark <;> omega

theorem flip (u : Cut) (x : Window d) :
    test (d:=d+1) (u,x) = if u=none then dark x else test x := by
  cases u <;> cases e : dot (full d) x <;> simp [test,dark,plus,dot,Quartz.full,e]

theorem across (i : Fin d) (x : Window d) (h : axis x i≠none) :
    test (put x i none) = dark x := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change x.1 ≠ none at h
      change test (d:=n+1) (none,x.2) = 2-test (d:=n+1) (x.1,x.2)
      rw [flip,flip,ite_eq_right h];rfl
    | succ i =>
      have y := ih i x.2 h
      have := sum x.2
      have := sum (put x.2 i none)
      change test (d:=n+1) (x.1,put x.2 i none) = 2-test (d:=n+1) (x.1,x.2)
      rw [flip,flip];split <;> omega

theorem route (A : List (Box d)) (i : Fin d) :
    3*census 1 1 (fun x => test x*source A i x) =
      census 1 1 (fun x => dark x*spoke A x i) := by
  have p (x : Window d) : test x*source A i x * allAt i (fun y => spoke A y i) x =
      3*(test x*source A i x) := by
    by_cases z : axis x i = none ∧ field A i x % 2=1 ∧ count A x=0
    · have u : count A (put x i none)=0 := by rw [←z.1,put_back,z.2.2]
      simp [source,z,allAt,sum4,sum3,spoke,axis_put_self,field_self,put_twice,u,Nat.mul_comm]
    simp [source,z]
  have q (x : Window d) : spoke A x i * allAt i (fun z => test z*source A i z) x =
      dark x*spoke A x i := by
    unfold spoke;split
    · next z => simp [allAt,sum4,sum3,source,axis_put_self,field_self,z.2.1,z.2.2,across i x z.1]
    simp
  simpa only [p,q,census_mul] using line_swap i (fun z => test z*source A i z) (fun x => spoke A x i)

def cold (A : List (Box d)) (x : Window d) :=
  if count A x=0 then CometCore.bit A x else 0

def bill (A : List (Box d)) := census 1 1 (fun x => test x*cold A x)
def demand (A : List (Box d)) := census 1 1 (fun x => dark x*pressure A x)

theorem transfer (A : List (Box d)) : 3*bill A ≤ demand A := by
  have a (x : Window d) : test x*cold A x ≤ sumI (fun i => test x*source A i x) := by
    rw [sumI_mul]
    apply Nat.mul_le_mul_left
    unfold cold;split
    · next z =>
      by_cases y : CometCore.bit A x=0
      · omega
      obtain ⟨j,u,w⟩ := origin z y
      have h := sumI_ge (fun i => source A i x) j
      rw [show source A j x=1 by simp [source,u,w,z]] at h
      unfold CometCore.bit;omega
    exact Nat.zero_le _
  have t := Nat.mul_le_mul_left 3 (census_mono 1 1 a)
  rw [census_sumI 1 1 (fun i x => test x*source A i x),←sumI_mul] at t
  simp only [route] at t
  rw [←census_sumI 1 1 (fun i x => dark x*spoke A x i)] at t
  simpa only [sumI_mul,bill,demand,Quartz.pressure] using t

theorem marks (A : List (Box d)) :
    census 1 1 (fun x => dark x*count A x)+2^d*total A bonus = 2^d*A.length := by
  have e : (fun x => test x*count A x + dark x*count A x) =
      (fun x => 2*count A x) := by
    funext x;rw [←Nat.add_mul,sum]
  have t := congrArg (census 1 1) e
  rw [census_add,censusMark,census_mul,census_count,Nat.mul_add] at t
  omega

theorem fillPrice (p : FlareCut.Balanced A) (h : Fills A M) :
    2*(2^d*2^d+2^d) ≤ 2^d*(A.length+total A bonus)+
      2*bill A+2*(2^d*(M.length+total M bonus)) := by
  have w (x : Window d) : 2*test x ≤ test x*count A x +
      2*(test x*cold A x)+2*(test x*count M x) := by
    have a := Nat.mul_le_mul_left (test x) (ready p h x)
    unfold Quartz.load budget at a
    unfold cold;grind
  have a := census_mono 1 1 w
  rw [census_mul,testCount,census_add,census_add,censusMark,census_mul,census_mul,censusMark] at a
  exact a

end Ternary.Tide
