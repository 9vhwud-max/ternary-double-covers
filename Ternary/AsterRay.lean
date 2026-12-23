import Ternary.ZincCharge

/-! Two certificates that a specified column cannot vanish at
any of the three letters. No bound on dimension or size. -/
namespace Ternary.Aster
open Lower Chart Joint Support Wren Xylem
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box (d+1))} {i j : Fin (d+1)}

def budget1 (L : List (Box (d+1))) (i : Fin (d+1)) :=
  sum3 (fun v => C (restrictList L i v) 1)

private theorem pair_le {n : Nat} (f : Fin n → Nat) {r t : Fin n} (ne : r ≠ t) :
    f r + f t ≤ sumI f := by
  have h := sumI_mono (fun i => show
      f r * (if i=r then 1 else 0) + f t * (if i=t then 1 else 0) ≤ f i by
    by_cases a : i=r
    · simp [a,ne]
    by_cases b : i=t
    · simp [b,Ne.symm ne]
    simp [a,b])
  simpa only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] using h

theorem even_charge (h : Double L) (ha : C L 0 = 0) (hi : Xi L i = 0)
    (v : Fin 3) (ev : Y L i j v % 2 = 0) :
    Y L i j v + 3 ≤ C (restrictList L i v) 1 := by
  obtain ⟨k,hk⟩ := find_odd _ (odd_row h ha i hi v)
  have jk : j ≠ k := by intro e; subst k; omega
  have en := Y_ne_one h ha i hi k v
  have b := pair_le (fun r => Y L i r v) jk
  rw [sumY] at b
  omega

theorem blank_lit (h : Double L) (ij : i ≠ j) (ha : C L 0 = 0)
    (hi : Xi L i = 0) (hj : Xi L j = 0) (ev : Xij L i j % 2 = 0)
    (light : budget1 L i < 2*Xij L i j + 9) (v : Fin 3) :
    0 < Y L i j v := by
  apply Nat.lt_of_not_ge
  intro miss
  have b := Y_sum L i j ij
  simp only [sum3,hj] at b
  have bound (w) : Y L i j w ≤ Xij L i j := by
    have := Y_cap L i j ij w
    omega
  have := bound 0
  have := bound 1
  have := bound 2
  have all : Y L i j 0 % 2 = 0 ∧ Y L i j 1 % 2 = 0 ∧ Y L i j 2 % 2 = 0 := by
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
  have := even_charge h ha hi 0 all.1
  have := even_charge h ha hi 1 all.2.1
  have := even_charge h ha hi 2 all.2.2
  simp only [budget1,sum3] at light
  omega

theorem centre_lit (h : Double L) (ij : i ≠ j) (ha : C L 0 = 0)
    (hi : Xi L i = 3) (hj : Xi L j = 0) (three : Xij L i j = 3)
    (light : budget1 L i = 6) (v : Fin 3) :
    Y L i j v = 2 := by
  have g := empty_faces L i
  have b := Y_sum L i j ij
  simp only [budget1,sum3,hj,ha,hi,three] at b g light
  have cap (w) : C (restrictList L i w) 0 ≤ 2 := by
    have := one_cut L i w
    have := empty_even (restrict_double h i w)
    omega
  have := cap 0
  have := cap 1
  have := cap 2
  have two (w : Fin 3) : C (restrictList L i w) 0 = 2 := by
    rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl <;> omega
  have lo (w) : Y L i j w ≤ C (restrictList L i w) 1 := by
    rw [← sumY]; exact sumI_ge (fun r => Y L i r w) j
  have := lo 0
  have := lo 1
  have := lo 2
  have wy (w) : Y L i j w ≤ 2 := by
    have eq : Y L i j w = C (restrictList L i w) 1 := by
      rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl <;> omega
    have p := low_parity (restrict_double h i w)
    have := two w
    have := Y_cap L i j ij w
    omega
  have := wy 0
  have := wy 1
  have := wy 2
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

/-- Literal interchanging of two restrictions, retaining the third axis. -/
theorem cross (A : List (Box (d+3))) (v w : Fin 3) :
    Y (restrictList A 0 v) 0 1 w = Y (restrictList A 1 w) 0 1 v := by
  unfold Y
  rw [restrict_total,restrict_total]
  apply congrArg (total A)
  funext x
  obtain ⟨a,b,c,t⟩ := x
  change a.hit v * (if (0 : Fin (d+2))=1 then 0 else
      if pairs (d:=d+2) (b,c,t) = isPair b + 1 then b.hit w * isPair c else 0) =
    b.hit w * (if (0 : Fin (d+2))=1 then 0 else
      if pairs (d:=d+2) (a,c,t) = isPair a + 1 then a.hit v * isPair c else 0)
  have ne : (0 : Fin (d+2)) ≠ 1 := by simp
  have e (s : Side) : pairs (d:=d+2) (s,c,t) = isPair s + pairs (d:=d+1) (c,t) := by
    cases s <;> simp [pairs,isPair,Nat.add_comm]
  simp only [ne,ite_false,e,Nat.add_left_cancel_iff]
  split <;> first | ac_rfl | simp

end Ternary.Aster
