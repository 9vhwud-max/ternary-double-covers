import Ternary.IslandSize
import Ternary.IslandSizeProfile

/-! Split the same family along an arbitrary direction. -/
namespace Ternary.Active.Refine.SmallGrid
open Lower Chart
variable {d : Nat} {P : Window d → Nat} {M : Fin d → Window d → Nat}

def slice (P : Window d → Nat) (i : Fin d) (u : Cut) (c : Window d) :=
  if axis c i = u then P c else 0

def sectionM (M : Fin d → Window d → Nat) (i : Fin d) (u : Cut) (j : Fin d) :=
  if j=i then fun _ => 0 else slice (M j) i u

def amount (M : Fin d → Window d → Nat) :=
  census 1 1 (fun c => sumI (fun i => M i c))

theorem amount_sum (M : Fin d → Window d → Nat) :
    amount M = sumI (fun i => census 1 1 (M i)) := census_sumI 1 1 M

theorem mark_slice (h : Marks P M) (i : Fin d) (u : Cut) :
    Marks (slice P i u) (sectionM M i u) := by
  intro j c
  by_cases e : j=i
  · left; simp [sectionM,e,allAt,sum4,sum3]
  by_cases f : axis c i = u
  · simpa only [sectionM,ite_eq_right e,allAt,sum4,sum3,slice,axis_put_other _ _ _ _ e,
      ite_eq_left f] using h j c
  left
  simp [sectionM,e,allAt,sum4,sum3,slice,axis_put_other _ _ _ _ e,f]

theorem split_sum (P : Window d → Nat) (i : Fin d) :
    census 1 1 P = sum4 (fun u => census 1 1 (slice P i u)) := by
  unfold sum4 sum3
  rw [←census_add,←census_add,←census_add]
  apply congrArg (census 1 1)
  funext c
  cases e : axis c i with
  | none => simp [slice,e]
  | some t =>
    rcases (by omega : t=0 ∨ t=1 ∨ t=2) with a|a|a <;> subst t <;> simp [slice,e]

theorem split_amount (M : Fin d → Window d → Nat) (i : Fin d) :
    amount M = sum4 (fun u => amount (sectionM M i u)) + census 1 1 (M i) := by
  have row (j) : census 1 1 (M j) =
      sum4 (fun u => census 1 1 (sectionM M i u j)) +
      census 1 1 (M i) * (if j=i then 1 else 0) := by
    by_cases e : j=i
    · subst j; simp [sum4,sum3,sectionM,census_const]
    simpa [sectionM,e] using split_sum (M j) i
  have r := congrArg sumI (funext row)
  rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at r
  simpa only [amount_sum,sum4,sum3,sumI_add] using r

theorem line_mass (h : Marks P M) (i : Fin d) :
    3 * census 1 1 (M i) ≤ census 1 1 P := by
  have row (c) : 3*allAt i (M i) c ≤ allAt i P c := by
    have := h i c; omega
  have x := census_mono 1 1 row
  rw [census_mul,average,average] at x
  omega

private theorem mass_elsewhere (h : Marks P M) {i j : Fin d} (ne : j≠i) (a : Cut) :
    3*census 1 1 (M j) + census 1 1 (slice P i a) ≤
      census 1 1 P + 3*census 1 1 (sectionM M i a j) := by
  let p := fun c => if axis c i=a then 0 else P c
  let m := fun c => if axis c i=a then 0 else M j c
  have row (c) : 3*allAt j m c ≤ allAt j p c := by
    have r : 3*allAt j (M j) c ≤ allAt j P c := by have := h j c; omega
    by_cases x : axis c i=a
    · simp [m,p,allAt,sum4,sum3,axis_put_other _ _ _ _ ne,x]
    simpa [m,p,allAt,sum4,sum3,axis_put_other _ _ _ _ ne,x] using r
  have x := census_mono 1 1 row
  rw [census_mul,average,average] at x
  have e : (fun c => p c + slice P i a c) = P := by
    funext c; unfold p slice; split <;> omega
  have f : (fun c => m c + sectionM M i a j c) = M j := by
    funext c; rw [sectionM,ite_eq_right ne]; unfold m slice; split <;> omega
  have z := congrArg (census 1 1) e
  have y := congrArg (census 1 1) f
  rw [census_add] at z y
  omega

theorem axis_caps (h : Marks P M) (bnd : ∀ c, P c≤1) (i : Fin d)
    {a b c v : Cut} (perm : ∀ f : Cut → Nat, f a+f b+f c+f v=sum4 f) :
    2*census 1 1 (M i) ≤ census 1 1 (slice P i b) + census 1 1 (slice P i c) +
      census 1 1 (slice P i v) ∧
    census 1 1 (M i) ≤ census 1 1 (slice P i c) + census 1 1 (slice P i v) := by
  have single (x : Window d) (u : Cut) :
      allAt i (slice P i u) x = P (put x i u) := by
    cases u with
    | none => simp [allAt,sum4,sum3,slice,axis_put_self]
    | some t =>
      rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with e|e|e <;> subst t <;>
        simp [allAt,sum4,sum3,slice,axis_put_self]
  have row (x) :
      2*allAt i (M i) x ≤ allAt i (slice P i b) x + allAt i (slice P i c) x +
        allAt i (slice P i v) x ∧
      allAt i (M i) x ≤ allAt i (slice P i c) x + allAt i (slice P i v) x := by
    have z := h i x
    have e : P (put x i a) + P (put x i b) + P (put x i c) + P (put x i v) =
        allAt i P x := perm (fun u => P (put x i u))
    have := bnd (put x i a)
    have := bnd (put x i b)
    rw [single,single,single]
    omega
  have t := census_mono 1 1 (fun x => (row x).1)
  have u := census_mono 1 1 (fun x => (row x).2)
  simp only [census_mul,census_add,average] at t u
  omega


private theorem shape (h : Marks P M) (bnd : ∀ c, P c≤1) (i : Fin d)
    (pos : 0 < census 1 1 (M i)) {m : Nat}
    (hm : census 1 1 P=44 ∧ m=45 ∨ census 1 1 P=26 ∧ m=24 ∨ census 1 1 P=27 ∧ m=27)
    (lo : m ≤ amount M) :
    amount M=m ∧ ∃ a : Cut,
      (census 1 1 P=44 ∧ ((census 1 1 (slice P i a)=27 ∧
         amount (sectionM M i a)=27 ∧ census 1 1 (M i)=8) ∨
        (census 1 1 (slice P i a)=26 ∧ amount (sectionM M i a)=24 ∧
          census 1 1 (M i)=9) ∨ census 1 1 (M i)=14)) ∨
      (census 1 1 P=26 ∧ census 1 1 (M i)=8) ∨
      (census 1 1 P=27 ∧ census 1 1 (M i)=9) := by
  let n (u) := census 1 1 (slice P i u)
  let l (u) := amount (sectionM M i u)
  obtain ⟨a,b,c,v,ab,bc,cv,perm⟩ := descending n
  have et : n a+n b+n c+n v = census 1 1 P :=
    (perm n).trans (split_sum P i).symm
  have em : amount M = l a+l b+l c+l v+census 1 1 (M i) := by
    rw [split_amount M i,←perm l]
  have cx : 2*census 1 1 (M i) ≤ n b+n c+n v ∧
      census 1 1 (M i) ≤ n c+n v := axis_caps h bnd i perm
  have localBound (u) (sz : n u ≤ 43) : l u ≤ capacity (n u) := by
    apply local_capacity _ _ _ (mark_slice h i u) sz
    intro x
    have := bnd x
    unfold slice; split <;> omega
  have e := tight hm ab bc cv et (localBound a (by omega)) (localBound b (by omega))
    (localBound c (by omega)) (localBound v (by omega)) (by omega) pos
    (line_mass h i) cx.1 cx.2
  exact ⟨em.trans e.1,a,e.2⟩

def live (M : Fin d → Window d → Nat) (i : Fin d) :=
  if census 1 1 (M i)=0 then 0 else 1

/-- Equality can only be attained by a family with at most four
active directions. The second split prevents all five from appearing
inside the largest section. -/
theorem five_not_tight (h : Marks P M) (bnd : ∀ c, P c≤1)
    (n : census 1 1 P=44) (lo : 45 ≤ amount M) (wide : 5 ≤ sumI (live M)) :
    False := by
  obtain ⟨i,pi⟩ : ∃ i, 0 < census 1 1 (M i) := by
    apply Classical.byContradiction
    intro no
    have zero (i) : live M i = 0 :=
      ite_eq_left (Nat.eq_zero_of_not_pos (fun p => no ⟨i,p⟩))
    rw [show live M = fun _ => 0 by funext i; exact zero i,sumI_zero] at wide
    contradiction
  have shapes (j) (p : 0 < census 1 1 (M j)) :=
    shape h bnd j p (Or.inl ⟨n,rfl⟩) lo
  obtain ⟨tot,a,ha⟩ := shapes i pi
  have total : sumI (fun j => census 1 1 (M j)) = 45 := (amount_sum M).symm.trans tot
  have sizes (j) : census 1 1 (M j)=0 ∨ census 1 1 (M j)=8 ∨
      census 1 1 (M j)=9 ∨ census 1 1 (M j)=14 := by
    by_cases e : 0 < census 1 1 (M j)
    · obtain ⟨_,b,hb⟩ := shapes j e
      omega
    omega
  have small (j) : census 1 1 (M j) ≤ 9 := by
    have each (k) : 8*live M k + (census 1 1 (M j)-8)*(if k=j then 1 else 0) ≤
        census 1 1 (M k) := by
      have := sizes k
      by_cases e : k=j
      · subst k
        rw [ite_eq_left rfl,Nat.mul_one]
        unfold live; split <;> omega
      rw [ite_eq_right e,Nat.mul_zero]
      unfold live; split <;> omega
    have s := sumI_mono each
    rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,Nat.mul_one,total] at s
    have := sizes j
    omega
  have si := small i
  have inA : (census 1 1 (slice P i a) = 26 ∧ amount (sectionM M i a) = 24) ∨
      (census 1 1 (slice P i a) = 27 ∧ amount (sectionM M i a) = 27) := by omega
  have inner := mark_slice h i a
  have bin (x) : slice P i a x ≤ 1 := by
    have := bnd x
    unfold slice; split <;> omega
  have scale (j) : 4*census 1 1 (M j) ≤
      5*census 1 1 (sectionM M i a j) + 36*(if j=i then 1 else 0) := by
    by_cases e : j=i
    · subst j; rw [ite_eq_left rfl]; omega
    rw [ite_eq_right e]
    have y := small j
    have z := sizes j
    have out := mass_elsewhere h e a
    by_cases nz : 0 < census 1 1 (sectionM M i a j)
    · obtain ⟨_,u,hu⟩ := shape inner bin j nz (m:=amount (sectionM M i a))
        (Or.inr inA) (Nat.le_refl _)
      omega
    omega
  have all := sumI_mono scale
  rw [sumI_mul,sumI_add,sumI_mul,sumI_mul,sumI_delta,total,←amount_sum] at all
  omega

end Ternary.Active.Refine.SmallGrid
