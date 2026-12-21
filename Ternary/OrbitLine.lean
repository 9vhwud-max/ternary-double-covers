import Ternary.FreeGlobal

/-! No transverse axis can point to star holes at all three letters. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Orbit
open Lower Chart SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b : Box d}
  {B : List (Box d)} {A : Box d → Fin d → Window d → Nat}

theorem cert (p : bit L x i ≠ 0) :
    field L i x % 2 = 1 ∧ count L (put x i none) = 0 ∧ count L x ≠ 0 := by
  unfold bit at p; split at p <;> simp_all

theorem empty_star (i : Fin d) (g : ∀ a, count L (put x i (some a)) = 0) :
    count L (put x i none) = 0 := by
  have f (b : Box d) (m : b ∈ L) : oddHit (put x i none) b ≤ 0 := by
    have t := Corner.odd_parity x b i
    simp only [allAt,sum4,sum3,Corner.absent m (g _)] at t
    unfold oddHit at *; omega
  simpa only [count,total_const,Nat.zero_mul,Nat.le_zero] using
    total_le L (oddHit (put x i none)) (fun _ => 0) f

private theorem no_three (cov : Double L) (ne : j ≠ i) (z : count L (put x i none) = 0)
    (h : ∀ a, bit L (put x i (some a)) j ≠ 0) : False := by
  have g (a) : count L (put (put x j none) i (some a)) = 0 := by
    rw [put_comm _ j i _ _ ne]; exact (cert (h a)).2.1
  have t := empty_star i g
  rw [put_comm _ j i _ _ ne] at t
  have p : field L j (put x i none) % 2 = 1 := by
    rw [field_line L x j i ne,sum3]
    have := (cert (h 0)).1; have := (cert (h 1)).1; have := (cert (h 2)).1
    omega
  have s := odd_unique cov j _ p
  have f : emptyAt L (put (put x i none) j none) = 1 := by simp [emptyAt,t]
  have q : emptyAt L (put (put x i none) j (axis (put x i none) j)) = 1 := by
    rw [put_back]; simp [emptyAt,z]
  have v : axis (put x i none) j ≠ none := by
    intro e
    have r := (cert (h 0)).2
    have u : axis (put x i (some 0)) j = none := by
      rw [axis_put_other _ _ _ _ (Ne.symm ne)] at e ⊢; exact e
    have k := r.1; rw [←u,put_back] at k; exact r.2 k
  simp only [allAt,sum4,sum3] at s
  cases w : axis (put x i none) j with
  | none => contradiction
  | some a =>
    rw [w] at q
    have t : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases t with rfl|rfl|rfl <;> omega

theorem across (cov : Double L) (z : count L (put x i none) = 0) (j : Fin d) :
    allAt i (fun y => bit L y j) x ≤ 2 + (if j=i then 1 else 0) := by
  have lim (a) : bit L (put x i (some a)) j ≤ 1 := by unfold bit; split <;> omega
  have n : bit L (put x i none) j = 0 := by simp [bit,z]
  have a := lim 0; have b := lim 1; have c := lim 2
  simp only [allAt,sum4,sum3,n]
  split
  · omega
  rename_i ne
  apply Nat.le_of_not_lt; intro p
  apply no_three cov ne z; intro v
  have e : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases e with rfl|rfl|rfl <;> omega

theorem all_sum (i : Fin d) (f : Fin d → Window d → Nat) (x : Window d) :
    sumI (fun j => allAt i (f j) x) = allAt i (fun y => sumI (fun j => f j y)) x := by
  simp only [allAt,sum4,sum3,sumI_add]

theorem ones (n : Nat) : sumI (fun _ : Fin n => 1) = n := by
  induction n <;> simp [sumI, *, Nat.add_comm]

theorem triangle (cov : Double L) (z : count L (put x i none) = 0) :
    allAt i (deg L) x ≤ 2*d+1 := by
  have h := sumI_mono (across cov z)
  rw [all_sum i (fun j y => bit L y j),sumI_add,sumI_delta] at h
  have t : sumI (fun _ : Fin d => 2) = 2*d := by
    have r := sumI_add (fun _ : Fin d => 1) (fun _ => 1)
    rw [ones] at r; rw [Nat.two_mul]; exact r
  rw [t] at h; exact h

end Ternary.Active.Refine.Foot.Offset.Free.Orbit
