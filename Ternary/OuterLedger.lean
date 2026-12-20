import Ternary.CascadeSelect

/-! Productive exterior lines. Clearing the shares at 60 gives an exact
balance, not just a worst-case estimate. A line records its net change
only at its unique hole. -/
namespace Ternary.Active.Refine.Cascade.Outer
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i j : Fin d} {x : Window d}

def Live (L : List (Box d)) (A : Fin d → Prop) (i : Fin d) (x : Window d) :=
  First L A i x ∧ ∃ u, count L (put x i u) = 0

def Stable (L : List (Box d)) (A : Fin d → Prop) (f : Window d → Nat) :=
  ∀ i x, Live L A i x → ∀ u, f (put x i u) = f x

noncomputable def bit (L : List (Box d)) (A : Fin d → Prop) (x : Window d) (i : Fin d) :=
  if Live L A i x then 1 else 0

noncomputable def degree (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  sumI (bit L A x)

theorem moved (p : Live L A i x) (u : Cut) : Live L A i (put x i u) := by
  obtain ⟨e,v,z⟩ := p
  exact ⟨preserve e u,v,by rw [put_twice,z]⟩

theorem here (p : Live L A i x) : active L A x = 1 :=
  ite_eq_left ⟨i,p.1.1,p.1.2.1⟩

theorem at_hole (p : First L A i x) (z : count L x = 0) : Live L A i x :=
  ⟨p,axis x i,by rw [put_back,z]⟩

theorem band_of (p : Live L A i x) (q : Live L A j x) : band L A i j = 1 := by
  have h := Nat.le_antisymm (p.1.2.2 j q.1.1 q.1.2.1) (q.1.2.2 i p.1.1 p.1.2.1)
  simp [band,q.1.1,component,same_component h]

theorem bounds (p : Live L A i x) :
    1 ≤ degree L A x ∧ degree L A x ≤ sumI (band L A i) := by
  constructor
  · exact Nat.le_trans (by simp [bit,p]) (sumI_ge (bit L A x) i)
  apply sumI_mono
  intro j
  by_cases q : Live L A j x
  · simp [bit,q,band_of p q]
  simp [bit,q]

theorem some_live (b : degree L A x ≠ 0) : ∃ i, Live L A i x := by
  apply Classical.byContradiction; intro no
  have t (i) : ¬Live L A i x := fun p => no ⟨i,p⟩
  have e : bit L A x = (fun _ => 0) := by funext i; simp [bit,t i]
  simp [degree,e,sumI_zero] at b

theorem live_hole (a : active L A x = 1) (z : count L x = 0) : ∃ i, Live L A i x := by
  unfold active at a
  split at a
  · rename_i p
    obtain ⟨i,q⟩ := locate p
    exact ⟨i,at_hole q z⟩
  contradiction

/-- The first two surplus units are available for paying the shares.
All remaining surplus is kept at the original window. -/
def units (L : List (Box d)) (x : Window d) := min (count L x - 1) 2

noncomputable def income (L : List (Box d)) (A : Fin d → Prop) (i : Fin d) (x : Window d) :=
  units L x * (60 / degree L A x * bit L A x i)

noncomputable def owner (L : List (Box d)) (A : Fin d → Prop) (i : Fin d) (x : Window d) :=
  emptyAt L x * bit L A x i

noncomputable def debit (L : List (Box d)) (A : Fin d → Prop) (x : Window d) (i : Fin d) :=
  60 / degree L A x * owner L A i x

noncomputable def credit (L : List (Box d)) (A : Fin d → Prop) (x : Window d) (i : Fin d) :=
  owner L A i x * allAt i (income L A i) x

noncomputable def gain (L : List (Box d)) (A : Fin d → Prop) (x : Window d) (i : Fin d) :=
  credit L A x i - debit L A x i

noncomputable def loss (L : List (Box d)) (A : Fin d → Prop) (x : Window d) (i : Fin d) :=
  debit L A x i - credit L A x i

noncomputable def reserve (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  if degree L A x = 0 then 60 * (active L A x * (count L x - 1)) else 60 * (count L x - 3)

noncomputable def bonus (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  reserve L A x + sumI (gain L A x)

noncomputable def tax (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  sumI (loss L A x)

theorem only_one (cov : Double L) (p : Live L A i x) : allAt i (owner L A i) x = 1 := by
  have a := odd_unique cov i x p.1.2.1
  have e : allAt i (owner L A i) x = allAt i (emptyAt L) x := by
    simp [allAt,sum4,sum3,owner,bit,moved p]
  rw [e]
  obtain ⟨u,h⟩ := p.2
  have z : emptyAt L (put x i u) = 1 := by simp [emptyAt,h]
  simp only [allAt,sum4,sum3] at a ⊢
  cases u with
  | none => omega
  | some v => rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

theorem remit (cov : Double L) (f : Window d → Nat) (stable : Stable L A f) (i : Fin d) :
    census 1 1 (fun x => f x * credit L A x i) = subtotal f (income L A i) := by
  let g x := f x * income L A i x
  have a (x) : f x * credit L A x i = owner L A i x * allAt i g x := by
    by_cases p : Live L A i x
    · simp only [credit,g,allAt,sum4,sum3,stable i x p,Nat.mul_add]
      ac_rfl
    simp [credit,owner,bit,p]
  have b (x) : g x * allAt i (owner L A i) x = g x := by
    by_cases p : Live L A i x
    · rw [only_one cov p,Nat.mul_one]
    simp [g,income,bit,p]
  rw [funext a,line_swap,funext b]
  rfl

private theorem audit (hw : ∀ i, A i → sumI (band L A i) ≤ 5) (x : Window d) :
    60 * active L A x + reserve L A x + sumI (fun i => income L A i x) =
      60 * (active L A x * count L x) + sumI (debit L A x) := by
  have a : sumI (fun i => income L A i x) = units L x * (60 / degree L A x * degree L A x) := by
    simp only [income,sumI_mul,degree]
  have b : sumI (debit L A x) = emptyAt L x * (60 / degree L A x * degree L A x) := by
    unfold debit owner
    rw [sumI_mul,sumI_mul,Nat.mul_left_comm]
    rfl
  rw [a,b]
  by_cases z : degree L A x = 0
  · by_cases y : active L A x = 1
    · have t : count L x ≠ 0 := by
        intro e
        obtain ⟨i,p⟩ := live_hole y e
        have := (bounds p).1; omega
      simp [reserve,z,y]; omega
    have h : active L A x = 0 := by have := outside_odd (L:=L) (A:=A) x; omega
    simp [reserve,z,h]
  obtain ⟨i,p⟩ := some_live z
  have hi := Nat.le_trans (bounds p).2 (hw i p.1.1)
  have eq : 60 / degree L A x * degree L A x = 60 := by
    rcases (show degree L A x = 1 ∨ degree L A x = 2 ∨ degree L A x = 3 ∨
      degree L A x = 4 ∨ degree L A x = 5 by omega) with e|e|e|e|e <;> rw [e] <;> decide
  rw [eq,here p]
  simp only [reserve,z,ite_false,units,emptyAt]
  split <;> omega

theorem balance (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (f : Window d → Nat) (stable : Stable L A f) :
    60 * subtotal f (active L A) + subtotal f (bonus L A) =
      60 * subtotal (fun x => f x * active L A x) (count L) + subtotal f (tax L A) := by
  let R (i : Fin d) (x : Window d) := f x * income L A i x
  let C (i : Fin d) (x : Window d) := f x * credit L A x i
  have tab (x) : 60 * (f x * active L A x) + f x * bonus L A x + sumI (fun i => R i x) =
      60 * (f x * active L A x * count L x) + f x * tax L A x + sumI (fun i => C i x) := by
    have a := audit hw x
    have d (i) : gain L A x i + debit L A x i = loss L A x i + credit L A x i := by
      unfold gain loss; omega
    have b := congrArg sumI (funext d)
    rw [sumI_add,sumI_add] at b
    have h : 60 * active L A x + bonus L A x + sumI (fun i => income L A i x) =
        60 * (active L A x * count L x) + tax L A x + sumI (credit L A x) := by
      unfold bonus tax; omega
    have e := congrArg (fun n => f x * n) h
    simp only [Nat.mul_add] at e
    simp only [R,C,sumI_mul]
    rw [Nat.mul_left_comm 60,Nat.mul_assoc (f x),Nat.mul_left_comm 60]
    exact e
  have a := congrArg (census 1 1) (funext tab)
  rw [census_add,census_add,census_add,census_add,census_mul,census_mul,
    census_sumI 1 1 R,census_sumI 1 1 C] at a
  have b : sumI (fun i => census 1 1 (C i)) = sumI (fun i => census 1 1 (R i)) :=
    congrArg sumI (funext (remit cov f stable))
  rw [b] at a
  exact Nat.add_right_cancel a

end Ternary.Active.Refine.Cascade.Outer
