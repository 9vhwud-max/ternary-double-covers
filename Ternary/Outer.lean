import Ternary.OuterShape

/-! A productive exterior with at most four axes per component has a
nonnegative balance. All exceptions in width five are tight triangles. -/
namespace Ternary.Active.Refine.Cascade.Outer
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i : Fin d} {x : Window d}

def Flat (L : List (Box d)) (A : Fin d → Prop) (i : Fin d) (x : Window d) :=
  degree L A x = 1 ∧ ∃ b c v, Row L A i x b c v ∧
    degree L A (put x i b) = 3 ∧ degree L A (put x i c) = 3 ∧ degree L A (put x i v) = 3 ∧
    count L (put x i b) = 2 ∧ count L (put x i c) = 2 ∧ count L (put x i v) = 2

private theorem tab : ∀ i j k : Fin 4,
    let p := i.val+1
    let q := j.val+1
    let r := k.val+1
    p+q+r ≤ 9 → 60 ≤ 60/p+60/q+60/r ∧
      (60/p+60/q+60/r < 65 → p = 3 ∧ q = 3 ∧ r = 3) := by decide

theorem four_line (cov : Double L) (w : sumI (band L A i) ≤ 4)
    (p : Live L A i x) (z : count L x = 0) :
    loss L A x i = 0 ∧
    (2 ≤ degree L A x → 15 ≤ gain L A x i) ∧
    (¬Flat L A i x → 5 ≤ gain L A x i) := by
  obtain ⟨b,c,v,r⟩ := row cov p z
  have low (u) := (bounds (moved p u)).1
  have high (u) := Nat.le_trans (bounds (moved p u)).2 w
  have a := payment r.nb (low b) (Nat.le_trans (high b) (by decide))
  have e := payment r.nc (low c) (Nat.le_trans (high c) (by decide))
  have f := payment r.nv (low v) (Nat.le_trans (high v) (by decide))
  have cost (u) : 15 ≤ 60 / degree L A (put x i u) := by
    have l := low u; have g := high u
    rcases (show degree L A (put x i u) = 1 ∨ degree L A (put x i u) = 2 ∨
      degree L A (put x i u) = 3 ∨ degree L A (put x i u) = 4 by omega) with j|j|j|j <;>
      rw [j] <;> decide
  have data := r.revenue
  have lo := (bounds p).1
  have hi := Nat.le_trans (bounds p).2 w
  unfold loss gain
  rw [owner_charge p z]
  by_cases h : 2 ≤ degree L A x
  · have lt : 60 / degree L A x ≤ 30 := by
      rcases (show degree L A x = 2 ∨ degree L A x = 3 ∨ degree L A x = 4 by omega)
        with u|u|u <;> rw [u] <;> decide
    have := cost b; have := cost c; have := cost v
    omega
  have one : degree L A x = 1 := by omega
  rw [one,show 60 / 1 = 60 by decide]
  have lim := r.limit
  have u := tab ⟨degree L A (put x i b)-1,by have := high b; omega⟩
    ⟨degree L A (put x i c)-1,by have := high c; omega⟩
    ⟨degree L A (put x i v)-1,by have := high v; omega⟩
  dsimp only at u
  rw [Nat.sub_add_cancel (low b),Nat.sub_add_cancel (low c),Nat.sub_add_cancel (low v)] at u
  specialize u (by omega)
  refine ⟨by omega,by omega,?_⟩
  intro bad
  by_cases large : 65 ≤ credit L A x i
  · omega
  obtain ⟨g₁,g₂,g₃⟩ := u.2 (by omega)
  exact False.elim (bad ⟨one,b,c,v,r,g₁,g₂,g₃,by omega,by omega,by omega⟩)

theorem tax_free (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (x : Window d) : tax L A x = 0 := by
  have no (i) : loss L A x i = 0 := by
    apply Classical.byContradiction
    intro b
    obtain ⟨p,z⟩ := incurred b
    exact b (four_line cov (hw i p.1.1) p z).1
  rw [tax,funext no,sumI_zero]

theorem tied_bonus (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (z : count L x = 0) (t : 2 ≤ degree L A x) :
    15 * degree L A x ≤ bonus L A x := by
  have q (i) : 15 * bit L A x i ≤ gain L A x i := by
    by_cases p : Live L A i x
    · rw [bit,ite_eq_left p,Nat.mul_one]
      exact (four_line cov (hw i p.1.1) p z).2.1 t
    simp [bit,p]
  have a := sumI_mono q
  rw [sumI_mul] at a
  exact Nat.le_trans a (Nat.le_add_left _ _)

theorem heavy_bonus (a : active L A x = 1) (h : 4 ≤ count L x) :
    60 * (count L x - 3) ≤ bonus L A x := by
  unfold bonus reserve
  rw [a,Nat.one_mul]
  split <;> omega

theorem idle_bonus (a : active L A x = 1) (e : degree L A x = 0) :
    60 * (count L x - 1) ≤ bonus L A x := by
  simp [bonus,reserve,a,e]

theorem four_balance (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (f : Window d → Nat) (stable : Stable L A f) :
    60 * subtotal f (active L A) + subtotal f (bonus L A) =
      60 * subtotal (fun x => f x * active L A x) (count L) := by
  have w (i) (a : A i) := Nat.le_trans (hw i a) (show 4 ≤ 5 by decide)
  have h := balance cov w f stable
  have z : subtotal f (tax L A) = 0 := by
    simp [subtotal,tax_free cov hw,census_const]
  rwa [z,Nat.add_zero] at h

theorem four (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 4) :
    census 1 1 (active L A) ≤ subtotal (active L A) (count L) := by
  have e := four_balance cov hw (fun _ => 1) (fun _ _ _ _ => rfl)
  simp only [subtotal,Nat.one_mul] at e
  change 60*census 1 1 (active L A) + census 1 1 (bonus L A) = 60*subtotal (active L A) (count L) at e
  omega

theorem settle (cov : Double L) (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (payY : 60 * census 1 1 (Y L A) + census 1 1 (tax L A) ≤
      60 * subtotal (Y L A) (count L) + census 1 1 (bonus L A)) :
    2^d ≤ L.length := by
  have e := balance cov hw (fun _ => 1) (fun _ _ _ _ => rfl)
  have v : census 1 1 (active L A) + census 1 1 (Y L A) = 4^d := by
    rw [←census_add,funext (outside_odd (L:=L) (A:=A)),census_const,Nat.one_mul]
  have m : subtotal (active L A) (count L) + subtotal (Y L A) (count L) = 2^d * L.length := by
    unfold subtotal; rw [←census_add]
    simp only [←Nat.add_mul,outside_odd,Nat.one_mul,census_count]
  simp only [subtotal,Nat.one_mul] at e
  change 60*census 1 1 (active L A) + census 1 1 (bonus L A) =
    60*subtotal (active L A) (count L) + census 1 1 (tax L A) at e
  rw [show 4^d = 2^d * 2^d by rw [←Nat.mul_pow]] at v
  exact Nat.le_of_mul_le_mul_left (by omega : 2^d * 2^d ≤ 2^d * L.length) (Nat.two_pow_pos _)

end Ternary.Active.Refine.Cascade.Outer
