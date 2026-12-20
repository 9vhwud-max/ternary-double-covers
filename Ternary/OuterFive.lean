import Ternary.Outer

/-! At width five only four sorted triples can incur a charge, and
each such charge is supported by three light positive windows. -/
namespace Ternary.Active.Refine.Cascade.Outer
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i : Fin d} {x : Window d}

def Tight (L : List (Box d)) (A : Fin d → Prop) (i : Fin d) (x : Window d) :=
  Live L A i x ∧ count L x = 0 ∧ degree L A x = 1 ∧ sumI (band L A i) = 5 ∧
    triangle (fun u => count L (put x i u)) (fun u => degree L A (put x i u))

noncomputable def danger (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  if ∃ i, Tight L A i x then 1 else 0

theorem five_tied (cov : Double L) (w : sumI (band L A i) ≤ 5)
    (p : Live L A i x) (z : count L x = 0) (t : 2 ≤ degree L A x) : 6 ≤ gain L A x i := by
  obtain ⟨b,c,v,r⟩ := row cov p z
  have low (u) := (bounds (moved p u)).1
  have high (u) := Nat.le_trans (bounds (moved p u)).2 w
  have q (u) : 12 ≤ 60 / degree L A (put x i u) :=
    (min_pay (t:=degree L A (put x i u)) ⟨rfl,low u,high u⟩).1
  have a := Nat.le_trans (q b) (payment r.nb (low b) (high b)).1
  have d := Nat.le_trans (q c) (payment r.nc (low c) (high c)).1
  have e := Nat.le_trans (q v) (payment r.nv (low v) (high v)).1
  have g := min_pay (t:=degree L A x) ⟨rfl,(bounds p).1,Nat.le_trans (bounds p).2 w⟩
  rw [gain,owner_charge p z,r.revenue]; omega

theorem forced (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (b : loss L A x i ≠ 0) :
    Tight L A i x ∧ (loss L A x i = 3 ∨ loss L A x i = 5 ∨
      loss L A x i = 8 ∨ loss L A x i = 10) := by
  obtain ⟨p,z⟩ := incurred b
  have w := hw i p.1.1
  have solo : degree L A x = 1 := by
    have := (bounds p).1
    by_cases h : 2 ≤ degree L A x
    · have a := five_tied cov w p z h
      unfold loss at b; unfold gain at a; omega
    omega
  obtain ⟨u,v,r,m⟩ := row cov p z
  have low (s) := (bounds (moved p s)).1
  have high (s) := Nat.le_trans (bounds (moved p s)).2 w
  have a := payment m.nb (low u) (high u)
  have d := payment m.nc (low v) (high v)
  have e := payment m.nv (low r) (high r)
  have lim := m.limit
  have rev := m.revenue
  rw [loss,owner_charge p z,solo,show 60/1 = 60 by decide] at b ⊢
  obtain ⟨pat,ten,fifty⟩ := harsh ⟨rfl,low u,high u⟩ ⟨rfl,low v,high v⟩
    ⟨rfl,low r,high r⟩ m.order₁ m.order₂ (by omega) (by omega)
  have zu : count L (put x i u) = 2 := by omega
  have zv : count L (put x i v) = 2 := by omega
  have zr : count L (put x i r) = 2 := by omega
  refine ⟨⟨p,z,solo,by omega,axis x i,u,v,r,m.distinct,by simp only [put_back,z],zu,zv,zr,
    by simp only [put_back,solo],pat⟩,?_⟩
  rw [rev,zu,zv,zr]
  rcases pat with ⟨g,h,k⟩|⟨g,h,k⟩|⟨g,h,k⟩|⟨g,h,k⟩ <;> rw [g,h,k] <;> decide

theorem tax_bound (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (x : Window d) : tax L A x ≤ 10 * danger L A x := by
  by_cases bad : ∃ i, loss L A x i ≠ 0
  · obtain ⟨i,b⟩ := bad
    have a := (forced cov hw b).1
    have one : danger L A x = 1 := ite_eq_left ⟨i,a⟩
    have each (j) : loss L A x j ≤ 10 * bit L A x j := by
      by_cases e : loss L A x j = 0
      · rw [e]; exact Nat.zero_le _
      have q := forced cov hw e
      rw [bit,ite_eq_left q.1.1,Nat.mul_one]; omega
    have q := sumI_mono each
    rw [sumI_mul] at q
    change tax L A x ≤ 10 * degree L A x at q
    rw [one,←a.2.2.1]; exact q
  have zero (i) : loss L A x i = 0 := Classical.byContradiction fun h => bad ⟨i,h⟩
  rw [tax,funext zero,sumI_zero]; exact Nat.zero_le _

theorem five (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (f : Window d → Nat) (stable : Stable L A f) :
    60 * subtotal f (active L A) + subtotal f (bonus L A) ≤
      60 * subtotal (fun x => f x * active L A x) (count L) + 10 * subtotal f (danger L A) := by
  rw [balance cov hw f stable]
  apply Nat.add_le_add_left
  unfold subtotal; rw [←census_mul]
  apply census_mono
  intro x; rw [Nat.mul_left_comm 10]
  exact Nat.mul_le_mul_left _ (tax_bound cov hw x)

end Ternary.Active.Refine.Cascade.Outer
