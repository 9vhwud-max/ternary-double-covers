import Ternary.RingTightMoment
/-! Comparing the contact deficit matrix with its transpose. -/
namespace Ternary.Active.Refine.Foot.Offset.RingTight
open Chart Lower Corner Cascade Toll Toll.Contact RG
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

private theorem rigidity (C N : Fin d → Nat) (M : Fin d → Fin d → Nat) (Z : Nat)
    (cap : sumI C ≤ 5) (bit : ∀ j, C j ≤ 1)
    (off : ∀ j, C j = 0 → N j = 0)
    (symm : ∀ j k, M j k = M k j)
    (dom : ∀ j k, M j k ≤ 2*N j * C k + 2*N j * (if k=j then 1 else 0))
    (cnt : sumI N = Z) (cost : 12*Z ≤ sumI (fun j => sumI (M j)) + 4)
    (big : 3 ≤ Z) : sumI C=5 ∧ ∃ u, Z=5*u ∧ ∀ j, N j = u * C j := by
  let D (j k) := 2*N j * C k + 2*N j * (if k=j then 1 else 0) - M j k
  let R (j) := sumI (D j)
  have refund (j k) : D j k + M j k = 2*N j * C k + 2*N j * (if k=j then 1 else 0) :=
    Nat.sub_add_cancel (dom j k)
  have row (j) : R j + sumI (M j) = (2*sumI C+2)*N j := by
    have t := congrArg sumI (funext (refund j))
    rw [sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_delta,Nat.mul_one,Nat.mul_right_comm] at t
    rw [Nat.add_mul]
    exact t
  have q := congrArg sumI (funext row)
  rw [sumI_add,sumI_mul,cnt] at q
  have five : sumI C = 5 := by
    apply Nat.le_antisymm cap
    apply Nat.le_of_not_lt; intro b
    have := Nat.mul_le_mul_right Z (show 2*sumI C+2 ≤ 10 by omega)
    omega
  rw [five] at q
  have limit : sumI R ≤ 4 := by omega
  have band (k) (v : C k=1) : 2*Z ≤ 10*N k + 4 ∧ 10*N k ≤ 2*Z + 4 := by
    have up (j) : 2*N j ≤ R j + 2*N k * C j := by
      by_cases e : k=j
      · subst j; rw [v,Nat.mul_one];omega
      have a := dom k j
      rw [ite_eq_right (Ne.symm e),Nat.mul_zero,Nat.add_zero,symm k j] at a
      have b := refund j k
      rw [v,Nat.mul_one] at b
      have : D j k ≤ R j := sumI_ge (D j) k
      omega
    have u := sumI_mono up
    rw [sumI_mul,cnt,sumI_add,sumI_mul,five] at u
    have dn (j) : M k j ≤ 2*N j + 2*N k * (if j=k then 1 else 0) := by
      by_cases e : j=k
      · subst j; simpa [v] using dom k k
      have a := dom j k
      rw [ite_eq_right (Ne.symm e),Nat.mul_zero,Nat.add_zero,symm j k,v,Nat.mul_one] at a
      omega
    have r := sumI_mono dn
    rw [sumI_add,sumI_mul,cnt,sumI_mul,sumI_delta] at r
    have b := row k
    rw [five] at b
    have := sumI_ge R k
    omega
  obtain ⟨k,v⟩ : ∃ k, C k=1 := by
    apply Classical.byContradiction; intro no
    have z (j) : C j=0 := by have := bit j;have : C j ≠ 1 := fun e => no ⟨j,e⟩; omega
    rw [funext z,sumI_zero] at five;contradiction
  have eq (j) : N j=N k * C j := by
    by_cases e : C j=0
    · simp [e,off j e]
    have y : C j=1 := by have := bit j;omega
    rw [y,Nat.mul_one]
    have := band j y;have := band k v;omega
  have t := congrArg sumI (funext eq)
  rw [sumI_mul,cnt,five] at t
  exact ⟨five,N k,by omega,eq⟩

/-- At most four missed contacts force exact balance across the component. -/
theorem equal_axes (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0)
    (big : 3 ≤ subtotal K (emptyAt L))
    (tight : 12*subtotal K (occupied L) ≤ 10*subtotal K (emptyAt L)+4) :
    sumI (component L i)=5 ∧ ∃ u, subtotal K (emptyAt L) = 5*u ∧
      ∀ j, lines L K j = u * component L i j := by
  obtain ⟨t,v⟩ := mass h w s m
  apply rigidity (component L i) (lines L K) (meet L K) _ (w i) _ _ (opposite h s) (cap s m) t _ big
  · intro j; unfold component; split <;> decide
  · intro j z
    have e (x) : holeAt L K j x = 0 := by
      by_cases n : K x=0
      · simp [holeAt,n]
      have p : ¬serves L j x := by
        intro g
        have r := (fixed_outside s.direction (s.connected x n)).2 j g
        have : component L i j=1 := ite_eq_left (same_component r.symm)
        omega
      simp [holeAt,vote,p]
    simp [lines,funext e,census_const]
  omega

theorem equal_counts (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0)
    (big : 3 ≤ subtotal K (emptyAt L))
    (tight : 12*subtotal K (occupied L) ≤ 10*subtotal K (emptyAt L)+4) :
    ∃ u, subtotal K (emptyAt L) = 5*u := by
  obtain ⟨_,u,e,_⟩ := equal_axes h w s m big tight
  exact ⟨u,e⟩

end Ternary.Active.Refine.Foot.Offset.RingTight
