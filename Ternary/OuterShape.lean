import Ternary.OuterLedger

/-! The three positive entries of a productive exterior line.
A productive axis that comes into play after leaving the hole
must be in the same component as its direction. -/
namespace Ternary.Active.Refine.Cascade.Outer
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i j : Fin d} {x : Window d}

/-- Only members of the exterior slice of the component are counted. -/
theorem pressure (p : Live L A i x) (z : count L x = 0) :
    allAt i (degree L A) x ≤ 2 * degree L A x + 2 * sumI (band L A i) := by
  have bound (j) : newPeer L (level L A) i x j + bit L A x j ≤ band L A i j := by
    by_cases q : Live L A j x
    · simp [bit,q,band_of p q,newPeer,q.1.2.1]
    rw [bit,ite_eq_right q,Nat.add_zero]
    unfold newPeer
    split
    · rename_i e
      have a : A j := by
        apply Classical.byContradiction; intro b
        simp [level,b,p.1.1] at e
      have t : rank L j = rank L i := by simpa [level,a,p.1.1] using e.1
      simp [band,a,component,same_component t.symm]
    exact Nat.zero_le _
  have b := sumI_mono bound
  rw [sumI_add] at b
  have atx : many L (level L A) i x = degree L A x := by
    change sumI (fun j => if level L A j = level L A i then field L j x % 2 else 0) = _
    apply congrArg sumI
    funext j
    by_cases q : Live L A j x
    · obtain ⟨e,o⟩ := (together p.1).mp q.1
      simp [bit,q,e,o]
    rw [bit,ite_eq_right q]
    split
    · rename_i e
      have h : field L j x % 2 ≠ 1 := fun o => q (at_hole ((together p.1).mpr ⟨e,o⟩) z)
      omega
    rfl
  have child (u) : degree L A (put x i u) ≤ many L (level L A) i (put x i u) := by
    change degree L A _ ≤ sumI
      (fun j => if level L A j = level L A i then field L j (put x i u) % 2 else 0)
    apply sumI_mono
    intro j
    by_cases q : Live L A j (put x i u)
    · obtain ⟨e,o⟩ := (together (moved p u).1).mp q.1
      simp [bit,q,e,o]
    simp [bit,q]
  have f := competitor (L:=L) (r:=level L A) x i
  rw [atx] at f
  have v := Nat.add_le_add (child none)
    (Nat.add_le_add (Nat.add_le_add (child (some 0)) (child (some 1))) (child (some 2)))
  change _ + degree L A x ≤ _ at b
  simp only [allAt,sum4,sum3] at f ⊢
  omega

def amount (n t : Nat) := min (n-1) 2 * (60 / t)

/-- Rows are sorted by the productive degrees of their positive entries. -/
structure Row (L : List (Box d)) (A : Fin d → Prop) (i : Fin d) (x : Window d)
    (b c v : Cut) : Prop where
  distinct : [axis x i,b,c,v].Nodup
  order₁ : degree L A (put x i b) ≤ degree L A (put x i c)
  order₂ : degree L A (put x i c) ≤ degree L A (put x i v)
  nb : 2 ≤ count L (put x i b) ∧ count L (put x i b) % 2 = 0
  nc : 2 ≤ count L (put x i c) ∧ count L (put x i c) % 2 = 0
  nv : 2 ≤ count L (put x i v) ∧ count L (put x i v) % 2 = 0
  limit : degree L A (put x i b) + degree L A (put x i c) + degree L A (put x i v) ≤
    degree L A x + 2*sumI (band L A i)
  revenue : credit L A x i =
    amount (count L (put x i b)) (degree L A (put x i b)) +
    amount (count L (put x i c)) (degree L A (put x i c)) +
    amount (count L (put x i v)) (degree L A (put x i v))

theorem row (cov : Double L) (p : Live L A i x) (z : count L x = 0) :
    ∃ b c v, Row L A i x b c v := by
  obtain ⟨b,c,v,s,t,h⟩ := arrange (fun u => degree L A (put x i u)) (axis x i)
  have a := odd_unique cov i x p.1.2.1
  rw [allAt,←h,put_back,show emptyAt L x = 1 by simp [emptyAt,z]] at a
  have val (u) (e : emptyAt L (put x i u) = 0) :
      2 ≤ count L (put x i u) ∧ count L (put x i u) % 2 = 0 := by
    have k : count L (put x i u)%4 + 2*carry L (put x i u) = 2 := carry_formula cov _
    unfold emptyAt at e; split at e <;> omega
  refine ⟨b,c,v,unique h,s,t,val b (by omega),val c (by omega),val v (by omega),?_,?_⟩
  · have r := pressure p z
    rw [allAt,←h,put_back] at r; omega
  rw [credit,allAt,←h,put_back]
  simp [owner,emptyAt,z,income,units,amount,bit,p,moved p]

theorem payment {t n : Nat} (q : 2 ≤ n ∧ n % 2 = 0) (u : 1 ≤ t) (v : t ≤ 5) :
    60 / t ≤ amount n t ∧ (n ≠ 2 → 60 / t + 12 ≤ amount n t) := by
  have h : 12 ≤ 60 / t := (min_pay (t:=t) ⟨rfl,u,v⟩).1
  by_cases e : n=2
  · simp [amount,e]
  rw [amount,show min (n-1) 2 = 2 by omega]; omega

theorem owner_charge (p : Live L A i x) (z : count L x = 0) :
    debit L A x i = 60 / degree L A x := by
  simp [debit,owner,emptyAt,z,bit,p]

theorem incurred (b : loss L A x i ≠ 0) : Live L A i x ∧ count L x = 0 := by
  by_cases p : Live L A i x
  · by_cases z : count L x = 0
    · exact ⟨p,z⟩
    simp [loss,debit,owner,emptyAt,z] at b
  simp [loss,debit,owner,bit,p] at b

end Ternary.Active.Refine.Cascade.Outer
