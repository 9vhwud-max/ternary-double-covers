import Ternary.ActiveGrid

/-!
# The threshold with at most three active coordinate projections

Inactivity involves parity, not absence. The projected pair count
may be large as long as its multiplicity is even everywhere.
-/
namespace Ternary.Active
open Lower Chart
variable {d : Nat} {L : List (Box d)}

theorem mod_sum {f g : Fin d → Nat} (h : ∀ i, f i % 2 = g i % 2) :
    sumI f % 2 = sumI g % 2 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have ht := ih (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => h i.succ)
    have := h 0
    rw [sumI,sumI]; omega

private theorem keep_two (c : Window d) (i j : Fin d) (hne : i ≠ j)
    (off : ∀ t, t ≠ i → t ≠ j → inactive L t ∨ axis c t ≠ none) :
    carry L c = (term L c i + term L c j) % 2 := by
  have hn (t) : term L c t % 2 =
      (term L c i*(if t=i then 1 else 0) + term L c j*(if t=j then 1 else 0)) % 2 := by
    by_cases a : t=i
    · simp [a,hne]
    by_cases b : t=j
    · simp [b,Ne.symm hne]
    simp only [a,b,ite_false,Nat.mul_zero,Nat.add_zero]
    rcases off t a b with he|he
    · unfold term; split
      · exact he _
      · rfl
    · simp [term,he]
  have := mod_sum hn
  rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,sumI_delta,Nat.mul_one,Nat.mul_one] at this
  exact this

private theorem cell (c : Window d) (i j : Fin d) (hne : i ≠ j)
    (off : ∀ t, t ≠ i → t ≠ j → inactive L t ∨ axis c t ≠ none) :
    (∀ x y, carry L (put (put c i (some x)) j (some y)) = 0) ∧
    Plane (fun x y => carry L (put (put c i x) j y)) := by
  have cut (x y : Cut) : carry L (put (put c i x) j y) =
      ((if x = none then field L i (put (put c i x) j y) else 0) +
        (if y = none then field L j (put (put c i x) j y) else 0)) % 2 := by
    rw [keep_two _ i j hne]
    · simp only [term,axis_put_self,axis_put_other _ _ _ _ (Ne.symm hne)]
    · intro t ti tj
      rw [axis_put_other _ _ _ _ (Ne.symm tj),axis_put_other _ _ _ _ (Ne.symm ti)]
      exact off t ti tj
  constructor
  · intros; simp [cut]
  have hs := field_line L (put c i none) i j hne
  have ht := field_line L (put c j none) j i (Ne.symm hne)
  simp only [put_comm _ _ _ _ _ (Ne.symm hne)] at ht
  simp only [Plane,cut,ite_true,Option.some_ne_none,ite_false,Nat.zero_add,Nat.add_zero,sum3] at hs ht ⊢
  omega

theorem two_axes {L : List (Box d)} (h : Double L) (i j : Fin d) (hne : i ≠ j)
    (off : ∀ t, t ≠ i → t ≠ j → inactive L t) :
    5 * 2^d ≤ 4 * L.length := by
  have bound (c : Window d) : allAt i (allAt j (carry L)) c ≤ 6 := by
    have grid := cell (L := L) c i j hne (fun t hi hj => .inl (off t hi hj))
    exact square_bound (fun x y => carry L (put (put c i x) j y))
      (fun _ _ => Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))) grid.1 grid.2
  have ht := census_mono 1 1 bound
  rw [average,average,census_const] at ht
  change 4*(4*census 1 1 (carry L)) ≤ 6*4^d at ht
  have hc := carry_bound h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=d) (show 0 < 2 by decide))
  rw [← Nat.mul_assoc,Nat.mul_comm (2^d) 5,Nat.mul_assoc,← Nat.mul_pow]
  rw [← Nat.mul_assoc _ 4,Nat.mul_comm _ 4,Nat.mul_assoc]
  change 5*4^d ≤ 4*(2^d * L.length)
  omega

theorem three_axes (h : Double L) (i j k : Fin d)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (off : ∀ t, t ≠ i → t ≠ j → t ≠ k → inactive L t) :
    2^d ≤ L.length := by
  have bound (c : Window d) : allAt i (allAt j (allAt k (carry L))) c ≤ 32 := by
    have ex (x : Fin 3) := cell (L := L) (put c i (some x)) j k hjk (by
      intro t tj tk
      by_cases e : t=i
      · right; simp [e,axis_put_self]
      · exact .inl (off t e tj tk))
    have ey (y : Fin 3) := cell (L := L) (put c j (some y)) i k hik (by
      intro t ti tk
      by_cases e : t=j
      · right; simp [e,axis_put_self]
      · exact .inl (off t ti e tk))
    have ez (z : Fin 3) := cell (L := L) (put c k (some z)) i j hij (by
      intro t ti tj
      by_cases e : t=k
      · right; simp [e,axis_put_self]
      · exact .inl (off t ti tj e))
    apply grid_bound (fun x y z => carry L (put (put (put c i x) j y) k z))
    · intro _ _ _
      exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    · exact fun x => (ex x).1
    · exact fun x => (ex x).2
    · intro y
      simpa only [put_comm _ _ _ _ _ (Ne.symm hij)] using (ey y).2
    · intro z
      simpa only [put_comm _ _ _ _ _ (Ne.symm hik),put_comm _ _ _ _ _ (Ne.symm hjk)]
        using (ez z).2
  have ht := census_mono 1 1 bound
  rw [average,average,average,census_const] at ht
  change 4*(4*(4*census 1 1 (carry L))) ≤ 32*4^d at ht
  have hc := carry_bound h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=d) (show 0 < 2 by decide))
  rw [← Nat.mul_pow]
  change 4^d ≤ 2^d * L.length
  omega

end Ternary.Active
