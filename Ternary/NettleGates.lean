import Ternary.NettleVotes

/-! The row constraints in the natural binary support order. -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

section Three
variable {A : List (Box 3)} {i j k : Fin 3}

def rate3 (a i j k p q r : Nat) : Bool :=
  decide (6 ≤ a + 2*i + 2*(
    toll a i j p (capacity k r) +
    toll a i k q (capacity j r)))

theorem score3 (h : Modular A) (fr : Wren.Frame i j k) :
    rate3 (C A 0) (Xi A i) (Xi A j) (Xi A k)
      (Xij A i j) (Xij A i k) (Xij A j k) = true := by
  have req := required h i
  rw [sum_frame fr,diag_votes] at req
  obtain ⟨ij,ik,jk⟩ := fr
  have cj := charge h ij (r := capacity (Xi A k) (Xij A j k)) (by
    rw [sum_frame (show Wren.Frame i j k from ⟨ij,ik,jk⟩),diag_votes]
    have vk := capacity_le h jk
    omega)
  have ck := charge h ik (r := capacity (Xi A j) (Xij A j k)) (by
    rw [sum_frame (show Wren.Frame i j k from ⟨ij,ik,jk⟩),diag_votes]
    have vj := capacity_le h (Ne.symm jk)
    rw [Xij_symm A k j] at vj
    omega)
  unfold rate3
  apply decide_eq_true
  omega

def grid3 (a i j k p q r : Nat) :=
  rate3 a i j k p q r &&
  rate3 a j i k p r q &&
  rate3 a k i j q r p

def gate3 (x : P3) :=
  grid3 (c30 x) x.1.1.2 x.1.2.1 x.2.1.1 x.1.2.2 x.2.1.2 x.2.2.1

theorem test3 (h : Modular A) : gate3 (raw3 A) = true := by
  have e0 := score3 h (show Wren.Frame 0 1 2 from by unfold Wren.Frame; decide)
  have e1 := score3 h (show Wren.Frame 1 0 2 from by unfold Wren.Frame; decide)
  have e2 := score3 h (show Wren.Frame 2 0 1 from by unfold Wren.Frame; decide)
  simp only [Xij_symm A 1 0, Xij_symm A 2 0, Xij_symm A 2 1] at e0 e1 e2
  rw [raw_view]
  simp only [gate3,grid3,Bool.and_eq_true]
  exact ⟨⟨e0,e1⟩,e2⟩

end Three

section Four
private theorem two (L : List (Box 4)) :
    Joint.Xij L 0 1 = (table L).1.1.2.2 ∧
    Joint.Xij L 0 2 = (table L).1.2.1.2 ∧
    Joint.Xij L 0 3 = (table L).2.1.1.2 ∧
    Joint.Xij L 1 2 = (table L).1.2.2.1 ∧
    Joint.Xij L 1 3 = (table L).2.1.2.1 ∧
    Joint.Xij L 2 3 = (table L).2.2.1.1 := by
  simp only [Joint.Xij, table, Joint.freq, show (0 : Fin 4) ≠ 1 by decide,
    show (0 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 2 by decide,
    show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 3 by decide, ite_false]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals apply congrArg (total L); funext x; obtain ⟨a,b,c,d,_⟩ := x
  all_goals cases a <;> cases b <;> cases c <;> cases d <;> rfl

variable {A : List (Box 4)} {i j k l : Fin 4}

def rate4 (a i j k l p q r s t u : Nat) : Bool :=
  decide (6 ≤ a + 2*i + 2*(
    toll a i j p (capacity k s + capacity l t) +
    toll a i k q (capacity j s + capacity l u) +
    toll a i l r (capacity j t + capacity k u)))

theorem score4 (h : Modular A) (fr : Joint.Frame i j k l) :
    rate4 (C A 0) (Xi A i) (Xi A j) (Xi A k) (Xi A l)
      (Xij A i j) (Xij A i k) (Xij A i l) (Xij A j k) (Xij A j l) (Xij A k l) = true := by
  have req := required h i
  rw [four_sum fr,diag_votes] at req
  obtain ⟨ij,ik,il,jk,jl,kl,_⟩ := fr
  have cj := charge h ij (r := capacity (Xi A k) (Xij A j k) + capacity (Xi A l) (Xij A j l)) (by
    rw [four_sum (show Joint.Frame i j k l from ⟨ij,ik,il,jk,jl,kl,by intro t; omega⟩),diag_votes]
    have vk := capacity_le h jk
    have vl := capacity_le h jl
    omega)
  have ck := charge h ik (r := capacity (Xi A j) (Xij A j k) + capacity (Xi A l) (Xij A k l)) (by
    rw [four_sum (show Joint.Frame i j k l from ⟨ij,ik,il,jk,jl,kl,by intro t; omega⟩),diag_votes]
    have vj := capacity_le h (Ne.symm jk)
    rw [Xij_symm A k j] at vj
    have vl := capacity_le h kl
    omega)
  have cl := charge h il (r := capacity (Xi A j) (Xij A j l) + capacity (Xi A k) (Xij A k l)) (by
    rw [four_sum (show Joint.Frame i j k l from ⟨ij,ik,il,jk,jl,kl,by intro t; omega⟩),diag_votes]
    have vj := capacity_le h (Ne.symm jl)
    rw [Xij_symm A l j] at vj
    have vk := capacity_le h (Ne.symm kl)
    rw [Xij_symm A l k] at vk
    omega)
  unfold rate4
  apply decide_eq_true
  omega

def grid4 (a i j k l p q r s t u : Nat) :=
  rate4 a i j k l p q r s t u &&
  rate4 a j i k l p s t q r u &&
  rate4 a k i j l q s u p r t &&
  rate4 a l i j k r t u p q s

def gate4 (x : P4) :=
  grid4 (c40 x) x.1.1.1.2 x.1.1.2.1 x.1.2.1.1 x.2.1.1.1
    x.1.1.2.2 x.1.2.1.2 x.2.1.1.2 x.1.2.2.1 x.2.1.2.1 x.2.2.1.1

theorem test4 (h : Modular A) : gate4 (table A) = true := by
  have e0 := score4 h (show Joint.Frame 0 1 2 3 from by unfold Joint.Frame; decide)
  have e1 := score4 h (show Joint.Frame 1 0 2 3 from by unfold Joint.Frame; decide)
  have e2 := score4 h (show Joint.Frame 2 0 1 3 from by unfold Joint.Frame; decide)
  have e3 := score4 h (show Joint.Frame 3 0 1 2 from by unfold Joint.Frame; decide)
  simp only [Xij_symm A 1 0, Xij_symm A 2 0, Xij_symm A 3 0, Xij_symm A 2 1, Xij_symm A 3 1, Xij_symm A 3 2] at e0 e1 e2 e3
  obtain ⟨pq,pr,ps,qr,qs,rs⟩ := two A
  simp only [pq,pr,ps,qr,qs,rs] at e0 e1 e2 e3
  have r0 : Joint.C A 0 = (table A).1.1.1.1 := (Joint.freq_zero A).symm
  have t0 : Joint.Xi A 0 = (table A).1.1.1.2 := (Joint.freq_one A 0).symm
  have t1 : Joint.Xi A 1 = (table A).1.1.2.1 := (Joint.freq_one A 1).symm
  have t2 : Joint.Xi A 2 = (table A).1.2.1.1 := (Joint.freq_one A 2).symm
  have t3 : Joint.Xi A 3 = (table A).2.1.1.1 := (Joint.freq_one A 3).symm
  simp only [r0,t0,t1,t2,t3] at e0 e1 e2 e3
  simp only [gate4,grid4,Bool.and_eq_true]
  exact ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩

end Four

end Ternary.Nettle
