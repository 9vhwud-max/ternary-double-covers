import Ternary.ActiveLocal

/-! The odd-hit mass gives a strict gap up to four active directions. -/
namespace Ternary.Active
open Lower Chart SupportCode
variable {d : Nat} {L : List (Box d)} {i j k : Fin d}

private theorem face (h : Double L) (c : Window d) (hij : i ≠ j) :
    let f := fun x y => count L (put (put c i x) j y)
    (surface f = 0 ∨ 8 ≤ surface f) ∧
    ((∀ x y, clean L (put (put c i (some x)) j (some y))) →
      24 ≤ surface f ∧ (surface f = 24 → centre f = 18) ∧ centre f % 4 = 2) := by
  let f := fun x y => count L (put (put c i x) j y)
  have rows (x) : lineOK (f x) := on_line h j (put c i x)
  have cols (y) : lineOK (fun x => f x y) := by
    simpa only [f,put_comm _ _ _ _ _ (Ne.symm hij)] using
      (show lineOK (fun x => count L (put (put c j y) i x)) from on_line h i (put c j y))
  exact ⟨surface_min f rows cols, fun hc =>
    surface_ok f rows cols (fun x y => clean_count h _ (hc x y)) (square_dvd L c hij)⟩

private def tab (L : List (Box d)) (c : Window d) (i j k : Fin d) :=
  fun (x y z : Cut) => count L (put (put (put c i x) j y) k z)

private theorem axis_profile (h : Double L) (c : Window d) (i j k : Fin d) (hjk : j ≠ k)
    (clean3 : ∀ x y z, clean L (put (put (put c i (some x)) j (some y)) k (some z))) :
    profile3 (mass3 (tab L c i j k)) (core3 (tab L c i j k))
      (surface (tab L c i j k none)) :=
  make_profile _ (face h (put c i none) hjk).1
    (fun x => (face h (put c i (some x)) hjk).2 (clean3 x))

theorem cube_strict (h : Double L) (c : Window d) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (off : ∀ t, t ≠ i → t ≠ j → t ≠ k → inactive L t ∨ axis c t ≠ none) :
    88 ≤ allAt i (allAt j (allAt k (count L))) c := by
  have hc (x y z) : clean L (put (put (put c i (some x)) j (some y)) k (some z)) := by
    intro t
    by_cases tk : t = k
    · right; simp [tk,axis_put_self]
    rw [axis_put_other _ _ _ _ (Ne.symm tk)]
    by_cases tj : t = j
    · right; simp [tj,axis_put_self]
    rw [axis_put_other _ _ _ _ (Ne.symm tj)]
    by_cases ti : t = i
    · right; simp [ti,axis_put_self]
    rw [axis_put_other _ _ _ _ (Ne.symm ti)]
    exact off t ti tj tk
  apply cube_min (tab L c i j k)
  · exact axis_profile h c i j k hjk hc
  · have hy (y x z) : clean L (put (put (put c j (some y)) i (some x)) k (some z)) := by
      rw [put_comm _ _ _ _ _ (Ne.symm hij)]; exact hc x y z
    have he := axis_profile h c j i k hik hy
    unfold tab at he
    simpa only [tab,put_comm _ _ _ _ _ (Ne.symm hij)] using he
  · have hz (z x y) : clean L (put (put (put c k (some z)) i (some x)) j (some y)) := by
      rw [put_comm _ _ _ _ _ (Ne.symm hik),put_comm _ _ _ _ _ (Ne.symm hjk)]
      exact hc x y z
    have he := axis_profile h c k i j hij hz
    unfold tab at he
    simpa only [tab,put_comm _ _ _ _ _ (Ne.symm hik),put_comm _ _ _ _ _ (Ne.symm hjk)]
      using he
  · exact cube_dvd L c hij hik hjk

theorem census_count (L : List (Box d)) : census 1 1 (count L) = 2^d * L.length := by
  unfold count
  rw [census_total 1 1 L oddHit]
  simp only [odd_count,total_const]

theorem three_axes_strict (h : Double L) (i j k : Fin d)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (off : ∀ t, t ≠ i → t ≠ j → t ≠ k → inactive L t) :
    11 * 2^d ≤ 8 * L.length := by
  have bound (c : Window d) := cube_strict h c hij hik hjk
    (fun t ti tj tk => .inl (off t ti tj tk))
  have s := census_mono 1 1 bound
  rw [census_const,average,average,average,census_count] at s
  change 88*4^d ≤ 4*(4*(4*(2^d*L.length))) at s
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=d) (show 0<2 by decide))
  rw [← Nat.mul_assoc,Nat.mul_comm (2^d) 11,Nat.mul_assoc,← Nat.mul_pow]
  rw [← Nat.mul_assoc _ 8,Nat.mul_comm _ 8,Nat.mul_assoc]
  change 11*4^d ≤ 8*(2^d * L.length)
  omega

theorem four_axes (h : Double L) (i j k l : Fin d)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (off : ∀ t, t ≠ i → t ≠ j → t ≠ k → t ≠ l → inactive L t) :
    33 * 2^d ≤ 32 * L.length := by
  have bound (c : Window d) : 264 ≤ allAt l (allAt i (allAt j (allAt k (count L)))) c := by
    have hm (x : Fin 3) := cube_strict h (put c l (some x)) hij hik hjk (by
      intro t ti tj tk
      by_cases tl : t=l
      · right; simp [tl,axis_put_self]
      · exact .inl (off t ti tj tk tl))
    have := hm 0; have := hm 1; have := hm 2
    rw [allAt,sum4,sum3]
    omega
  have s := census_mono 1 1 bound
  rw [census_const,average,average,average,average,census_count] at s
  change 264*4^d ≤ 4*(4*(4*(4*(2^d*L.length)))) at s
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=d) (show 0<2 by decide))
  rw [← Nat.mul_assoc,Nat.mul_comm (2^d) 33,Nat.mul_assoc,← Nat.mul_pow]
  rw [← Nat.mul_assoc _ 32,Nat.mul_comm _ 32,Nat.mul_assoc]
  change 33*4^d ≤ 32*(2^d * L.length)
  omega

end Ternary.Active
