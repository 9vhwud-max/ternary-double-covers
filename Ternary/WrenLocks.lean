import Ternary.WrenCross

/-! Count the letters which a column can serve, before forgetting the cut. -/
namespace Ternary.Wren
open Lower Chart Joint
set_option maxHeartbeats 2600000

variable {d : Nat} {L : List (Box d)}

def room (a b c f : Nat) : Nat :=
  if c+f < 3 ∨ (a = 0 ∧ b = 0 ∧ c+2*f = 4) then 0 else (c+2*f)/3

def serves (p x : Nat) := if p=0 ∧ x%2=1 then 1 else 0

private theorem cell {p x : Nat} (no : p=0 → x≠1) :
    3*serves p x ≤ x := by
  unfold serves; split <;> omega

theorem diag (L : List (Box d)) (i : Fin d) (v : Fin 3) : Y L i i v = 0 := by
  simp [Y, total_const]

variable {A : List (Box (d+1))}

theorem no_unit (h : Double A) (i j : Fin (d+1)) (v : Fin 3)
    (p : C (restrictList A i v) 0 = 0) : Y A i j v ≠ 1 := by
  by_cases hi : i=j
  · rw [hi,diag]; decide
  obtain ⟨k,hk⟩ := two_cut A i j hi v
  rw [hk]
  exact Xi_no_one (restrict_double h i v) p k

private theorem four_units {x y z : Nat} (hx : x ≠ 1) (hy : y ≠ 1) (hz : z ≠ 1)
    (eq : x+y+z=4) : x%2 ≠ 1 ∧ y%2 ≠ 1 ∧ z%2 ≠ 1 := by omega

theorem column_price (h : Double A) (i j : Fin (d+1)) (ne : i ≠ j) :
    sum3 (fun v => serves (C (restrictList A i v) 0) (Y A i j v)) ≤
      room (C A 0) (Xi A i) (Xi A j) (Xij A i j) := by
  have hs := Y_sum A i j ne
  simp only [sum3] at hs ⊢
  have hc (v) := cell (no_unit h i j v)
  unfold room
  split
  · rename_i he
    rcases he with small | ⟨a,b,c⟩
    · have help (v) : serves (C (restrictList A i v) 0) (Y A i j v) = 0 := by
        have := hc v
        have := Y_cap A i j ne v
        omega
      simp only [help]; decide
    · have e := four_units (Y_ne_one h a i b j 0) (Y_ne_one h a i b j 1)
        (Y_ne_one h a i b j 2) (hs.trans c)
      simp [serves,e.1,e.2.1,e.2.2]
  · have := hc 0
    have := hc 1
    have := hc 2
    omega

def tariff (L : List (Box d)) (i j : Fin d) :=
  if i = j then 0 else room (C L 0) (Xi L i) (Xi L j) (Xij L i j)

/-- The bound uses exact column capacities independently of the dimension. -/
theorem row_price (h : Double L) (i : Fin d) :
    6 ≤ C L 0 + 2*Xi L i + 2*sumI (tariff L i) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let pay (v j) := serves (C (restrictList L i v) 0) (Y L i j v)
    have cost (v : Fin 3) : 2 ≤ C (restrictList L i v) 0 + 2*sumI (pay v) := by
      have hh := restrict_double h i v
      have := empty_even hh
      by_cases e : C (restrictList L i v) 0 = 0
      · have hp : sumI (fun j => Y L i j v) % 2 = 1 := by
          rw [sumY]
          have := low_parity hh
          omega
        obtain ⟨j,hj⟩ := find_odd _ hp
        have ge := sumI_ge (pay v) j
        rw [show pay v j = 1 by simp [pay,serves,e,hj]] at ge
        omega
      omega
    have s := sumI_mono (f := fun j => pay 0 j + pay 1 j + pay 2 j)
      (g := tariff L i) (fun j => by
        by_cases e : i=j
        · subst j; simp [tariff,pay,diag,serves]
        simp only [tariff, e, ite_false]
        exact column_price h i j e)
    rw [sumI_add,sumI_add] at s
    have eq := empty_faces L i
    simp only [sum3] at eq
    have := cost 0
    have := cost 1
    have := cost 2
    omega

/-- With at most two point boxes, a blank pair cannot occur just once. -/
theorem no_lone_pair (h : Double L) (empty : C L 0 ≤ 2) {i j : Fin d}
    (ne : i ≠ j) (hi : Xi L i = 0) (hj : Xi L j = 0) : Xij L i j ≠ 1 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    intro lone
    have e := empty_faces L i
    have s := Y_sum L i j ne
    simp only [sum3] at e s
    have av (v : Fin 3) : 2 * Y L i j v ≤ C (restrictList L i v) 0 := by
      have := Y_cap L i j ne v
      have := empty_even (restrict_double h i v)
      have := no_unit h i j v
      omega
    have := av 0
    have := av 1
    have := av 2
    omega

/-- Exactly six point hits in a row and a total of two one-pair hits
cannot come from a single rank-two occurrence. -/
theorem six_points (h : Double A) (i : Fin (d+1))
    (six : C A 0 + 2*Xi A i = 6)
    (low : ∀ v, C (restrictList A i v) 1 ≤ 1) :
    ∀ v, C (restrictList A i v) 1 = 0 := by
  have e := (empty_faces A i).trans six
  simp only [sum3] at e
  have av (v) : 2 ≤ C (restrictList A i v) 0 := by
    have hh := restrict_double h i v
    have := empty_even hh
    by_cases zero : C (restrictList A i v) 0 = 0
    · have po : sumI (Xi (restrictList A i v)) % 2 = 1 := by
        rw [sum_Xi]
        have := low_parity hh
        omega
      obtain ⟨j,hj⟩ := find_odd _ po
      have le := sumI_ge (Xi (restrictList A i v)) j
      rw [sum_Xi] at le
      have := Xi_no_one hh zero j
      have := low v
      omega
    omega
  intro v
  have eq : C (restrictList A i v) 0 = 2 := by
    have := av 0
    have := av 1
    have := av 2
    have hv : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv with rfl | rfl | rfl <;> omega
  have := low_parity (restrict_double h i v)
  have := low v
  omega

end Ternary.Wren
