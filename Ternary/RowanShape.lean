import Ternary.RowanRent

/-! The odd-letter costs also control arbitrarily large rank-one layers. -/
namespace Ternary.Rowan
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {d : Nat} {L : List (Box d)} {i j : Fin d}

/-- At most one odd entry for an odd total below nine, and none
for an even total below six. -/
theorem count_odd {x y z n : Nat} (a : x ≠ 1) (b : y ≠ 1) (c : z ≠ 1)
    (par : (x+y+z)%2 = n%2) (small : x+y+z < 6+3*(n%2)) :
    x%2 + y%2 + z%2 ≤ n%2 := by
  by_cases u : n%2=0 <;> omega

/-- No bound on the number of directions of size two. -/
theorem parity_rent (h : Double L) (ha : C L 0 = 0) (r : Nat) (hr : r ≤ 2)
    (odd : sumI (fun k => Xi L k % 2) = 1)
    (shape : ∀ k, Xi L k + 2*r ≤ 7 + 3*(Xi L k % 2))
    (i : Fin d) (hi : Xi L i = 0) : r ≤ sumI (fee L i) := by
  classical
  apply Nat.le_of_not_gt
  intro low
  let m (v : Fin 3) (j : Fin d) := Y L i j v % 2
  have lower (v : Fin 3) : 1 ≤ sumI (m v) := by
    obtain ⟨j,hj⟩ := find_odd _ (odd_row h ha i hi v)
    exact Nat.le_trans (show 1 ≤ m v j by exact Nat.le_of_eq (show m v j = 1 from hj).symm) (sumI_ge _ j)
  have upper (j : Fin d) : m 0 j + m 1 j + m 2 j ≤ Xi L j % 2 := by
    have cap := sumI_ge (fee L i) j
    by_cases hj : Xi L j = 0
    · have clear (v : Fin 3) : m v j = 0 := by
        apply Classical.byContradiction; intro bad
        have a : arrow L i j := ⟨v, by unfold m at bad; omega⟩
        have e : fee L i j = 2 := by simp [fee,hi,hj,a]
        omega
      simp [clear]
    have ne : i ≠ j := by intro e; subst j; contradiction
    have e : fee L i j = Xij L i j := by simp [fee,hi,hj]
    have eq := Y_sum L i j ne
    unfold sum3 at eq
    have b := shape j
    exact count_odd (Y_ne_one h ha i hi j 0) (Y_ne_one h ha i hi j 1)
      (Y_ne_one h ha i hi j 2) (by omega) (by omega)
  have p := sumI_mono upper
  rw [sumI_add,sumI_add,odd] at p
  have := lower 0
  have := lower 1
  have := lower 2
  omega

theorem parity_column (h : Double L) (ha : C L 0 = 0) (ne : i ≠ j)
    (r : Nat) (hr : r ≤ 2) (odd : sumI (fun k => Xi L k % 2) = 1)
    (shape : ∀ k, Xi L k + 2*r ≤ 7 + 3*(Xi L k % 2)) :
    r*d + Xi L i + Xi L j + Xij L i j ≤ C L 1 + C L 2 + 2*r :=
  two_rent h ha ne r (parity_rent h ha r hr odd shape) hr

theorem row (h : Double L) (i : Fin d) :
    18 ≤ 3*C L 0 + 2*C L 1 + 4*Xi L i + 4*deg L i := by
  have e := sumI_mono (fun j => show
      3*Wren.tariff L i j + Xi L i*(if j=i then 1 else 0) ≤ Xi L j+2*Xij L i j by
    by_cases eq : i=j
    · subst j; simp [Wren.tariff]
    simp only [Wren.tariff,eq,Ne.symm eq,ite_false,Nat.mul_zero,Nat.add_zero]
    unfold Wren.room
    split <;> omega)
  rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,sumI_add,sum_Xi,sumI_mul] at e
  have := Wren.row_price h i
  unfold deg
  omega

/-- The unrestricted column estimate, valid also with point boxes. -/
theorem full_column (h : Double L) (ne : i ≠ j) :
    18*d + 4*Xi L i + 4*Xi L j + 8*Xij L i j ≤
      (3*C L 0 + 2*C L 1)*(d-2) + 4*C L 1 + 8*C L 2 + 36 := by
  have a := across (fun k => 3*C L 0 + 2*C L 1 + 4*Xi L k + 4*deg L k)
    18 ne (fun k _ _ => row h k)
  have b : sumI (fun _ : Fin d => 3*C L 0 + 2*C L 1) =
      (3*C L 0 + 2*C L 1)*d := total_const_I _
  have b' : sumI (fun k => deg L k) = 2*C L 2 := sum_Xij L
  rw [sumI_add,sumI_add,b,sumI_mul,sumI_mul,sum_Xi,b'] at a
  have hi := sumI_ge (Xij L i) j
  have hj := sumI_ge (Xij L j) i
  rw [Xij_symm L j i] at hj
  have s : d-2+2 = d := by
    apply Classical.byContradiction; intro hi
    have : i=j := Fin.ext (by omega)
    exact ne this
  have t := congrArg (fun x => (3*C L 0 + 2*C L 1)*x) s
  rw [Nat.mul_add] at t
  unfold deg at a
  omega

end Ternary.Rowan
