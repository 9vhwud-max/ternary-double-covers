import Ternary.ForkCountJoint

/-! Incidences between the distinct blocked lines over every cut.
An occupied point with several such lines is billed just once. -/
namespace Ternary.Active.Refine.Cascade.ForkCount
open Lower Chart Outer Adapt
open scoped Classical
variable {d : Nat} {L : List (Box d)} {x : Window d} {i : Fin d}

noncomputable def meet (L : List (Box d)) (x : Window d) :=
  load (flag L) x * occupied L x

noncomputable def lit (L : List (Box d)) (x : Window d) :=
  if meet L x = 0 then 0 else 1

private theorem seen {f : Fin d → Nat} (g : sumI f ≠ 0) : ∃ i, f i ≠ 0 := by
  apply Classical.byContradiction
  intro no
  have e (i) : f i = 0 := Classical.byContradiction fun t => no ⟨i,t⟩
  rw [funext e,sumI_zero] at g; contradiction

private theorem origin (h : allAt i (flag L i) x ≠ 0) :
    ∃ y u, Witness L i y ∧ x = put y i u := by
  by_cases a : ∃ u, Witness L i (put x i u)
  · obtain ⟨u,v⟩ := a
    exact ⟨_,axis x i,v,by rw [put_twice,put_back]⟩
  have z (u) : ¬ Witness L i (put x i u) := fun v => a ⟨u,v⟩
  simp [allAt,sum4,sum3,flag,z] at h

def Linked (L : List (Box d)) (x : Window d) (i : Fin d) :=
  field L i x % 2 = 1 ∧ ∃ u, count L (put x i u) = 0

theorem light_crossing (cov : Double L) (m : meet L x ≠ 0) :
    count L x = 2 ∧ ∃ i j, i ≠ j ∧ Linked L x i ∧ Linked L x j := by
  have p : 0 < count L x := by
    by_cases a : count L x = 0
    · simp [meet,occupied,a] at m
    omega
  have h : load (flag L) x ≠ 0 := fun a => m (by simp [meet,a])
  obtain ⟨i,g⟩ := seen (f:=fun k => allAt k (flag L k) x) h
  obtain ⟨y,u,v,rfl⟩ := origin g
  obtain ⟨A,_,_,q⟩ := crossing cov v
  obtain ⟨w,j,r,e⟩ := q u p
  have a := moved (first v).2.1 u
  have n : i ≠ j := by
    intro t; subst j
    obtain ⟨x,z,_,b⟩ := e
    exact b (by rw [field_self])
  exact ⟨w,i,j,n,⟨a.1.2.1,a.2⟩,r.1.2.1,r.2⟩

theorem meet_bound (cov : Double L) (x : Window d) : meet L x ≤ deg L x := by
  have e (i) : allAt i (flag L i) x ≤ bit L (fun _ => True) x i := by
    by_cases a : allAt i (flag L i) x = 0
    · rw [a]; exact Nat.zero_le _
    obtain ⟨y,u,v,rfl⟩ := origin a
    have p := moved (first v).2.1 u
    have n (z) : flag L i z ≤ owner L (fun _ => True) i z := by
      by_cases q : Witness L i z
      · obtain ⟨w,g,_⟩ := first q
        simp [flag,q,owner,bit,g,emptyAt,w]
      simp [flag,q]
    have t : allAt i (flag L i) (put y i u) ≤ allAt i (owner L (fun _ => True) i) (put y i u) :=
      all_le n
    rw [only_one cov p] at t
    rw [bit,ite_eq_left p]; exact t
  have z : load (flag L) x ≤ deg L x := sumI_mono e
  unfold meet occupied; split <;> simp [z]

private theorem row_cost (cov : Double L) (five : Five L) (v : Witness L i x) :
    allAt i (occupied L) x = 3 ∧ allAt i (fun y => occupied L y * deg L y) x ≤ 11 := by
  obtain ⟨z,p,_⟩ := first v
  have t (j) : bit L (fun _ => True) x j = (if j=i then 1 else 0) := by
    by_cases a : j=i
    · subst j; simp [bit,p]
    have n : ¬ Live L (fun _ => True) j x := fun b => a (unique_first v b)
    simp [bit,n,a]
  have one : degree L (fun _ => True) x = 1 := by rw [degree,funext t,sumI_delta]
  have q := Outer.pressure p z
  rw [one,show band L (fun _ => True) i = component L i from by funext j; simp [band]] at q
  obtain ⟨u,w,r,_,_,perm⟩ := arrange (fun _ => 0) (axis x i)
  have a := odd_unique cov i x p.1.2.1
  rw [allAt,←perm,put_back,show emptyAt L x = 1 by simp [emptyAt,z]] at a
  have pos (t) (h : emptyAt L (put x i t) = 0) : occupied L (put x i t) = 1 := by
    unfold emptyAt at h; unfold occupied; split <;> split at h <;> omega
  rw [allAt,←perm,put_back,one] at q
  have := five i
  rw [allAt,←perm,put_back,allAt,←perm,put_back]
  simp only [show occupied L x = 0 by simp [occupied,z],pos u (by omega),
    pos w (by omega),pos r (by omega),Nat.one_mul,Nat.zero_mul,deg]
  exact ⟨trivial,by omega⟩

theorem moments (cov : Double L) (five : Five L) :
    census 1 1 (meet L) = 3 * census 1 1 (marked L) ∧
    subtotal (meet L) (deg L) ≤ 11 * census 1 1 (marked L) := by
  let P := fun y => occupied L y * deg L y
  have line (y : Window d) : paid (flag L) (occupied L) y = 3 * marked L y ∧
      paid (flag L) P y ≤ 11 * marked L y := by
    by_cases a : ∃ i, Witness L i y
    · rw [marked,ite_eq_left a]
      obtain ⟨i,v⟩ := a
      have eq (g : Window d → Nat) : paid (flag L) g y = allAt i g y := by
        have row (j) : flag L j y * allAt j g y = allAt i g y * (if j=i then 1 else 0) := by
          by_cases p : j=i
          · subst j; simp [flag,v]
          have n : ¬ Witness L j y := fun t => p (unique_first v (first t).2.1)
          simp [flag,n,p]
        rw [paid,funext row,sumI_mul,sumI_delta,Nat.mul_one]
      rw [eq,eq,Nat.mul_one,Nat.mul_one]; exact row_cost cov five v
    have no (j) : ¬ Witness L j y := fun t => a ⟨j,t⟩
    simp [paid,flag,no,marked,sumI_zero]
  have a := congrArg (census 1 1) (funext fun y => (line y).1)
  have b := census_mono 1 1 (fun y => (line y).2)
  rw [exchange,census_mul] at a b
  exact ⟨a,by simpa only [subtotal,meet,P,Nat.mul_assoc] using b⟩

end Ternary.Active.Refine.Cascade.ForkCount
