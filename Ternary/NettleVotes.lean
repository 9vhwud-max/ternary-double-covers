import Ternary.MallowLift

/-! Bidirectional column capacities for residue-two covers. The reverse witness
uses a real common subface, rather than two independently realizable margins. -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable {d : Nat} {A : List (Box (d+1))}

theorem reverse_three {L : List (Box (d+2))} (h : Modular L)
    {i j : Fin (d+2)} (ne : i ≠ j) (hi : Xi L i = 0) (hj : Xi L j = 0)
    {v w : Fin 3} (no : C (restrictList L i v) 0 = 0)
    (p : 3 ≤ Y L i j v) (q : 3 ≤ Y L j i w) : 4 ≤ Xij L i j := by
  obtain ⟨k,hk⟩ := keep i j ne
  let A := restrictList L i v
  have eq : Y L i j v = Xi A k := by
    unfold A Xi Y
    rw [restrict_total]
    apply congrArg (total L)
    funext x
    simp only [ne,ite_false,pairs_shrink x i,hk]
    grind
  have he := even0 (Active.Modular.restrict (Active.Modular.restrict h i v) k w)
  have le := one_cut A k w
  have low : Y L i j v + Y L j i w ≤
      Xi L i + Xi L j + Xij L i j + C (restrictList A k w) 0 := by
    unfold A Xi Xij Y C
    rw [restrict_total,restrict_total]
    simp only [ne,Ne.symm ne,ite_false,← total_plus]
    apply total_le
    intro x _
    rw [pairs_shrink x i,pairs_shrink (shrink x i) k,hk]
    cases axis x i <;> cases axis x j <;> simp [isPair,Side.hit] <;> grind
  have := Y_cap L i j ne v
  change C (restrictList A k w) 0 % 2 = 0 at he
  change C A 0 = 0 at no
  omega

theorem nonunit (h : Modular A) (i j : Fin (d+1)) (v : Fin 3)
    (p : C (restrictList A i v) 0 = 0) : Y A i j v ≠ 1 := by
  by_cases hi : i=j
  · rw [hi,diag]; decide
  obtain ⟨k,hk⟩ := two_cut A i j hi v
  rw [hk]
  exact not_one (Active.Modular.restrict h i v) p k

def votes (L : List (Box (d+1))) (i j : Fin (d+1)) : Nat :=
  sum3 (fun v => serves (C (restrictList L i v) 0) (Y L i j v))

theorem diag_votes (i : Fin (d+1)) : votes A i i = 0 := by
  simp [votes,sum3,serves,diag]

theorem required (h : Modular A) (i : Fin (d+1)) :
    6 ≤ C A 0 + 2*Xi A i + 2*sumI (votes A i) := by
  let pay (v j) := serves (C (restrictList A i v) 0) (Y A i j v)
  have cost (v : Fin 3) : 2 ≤ C (restrictList A i v) 0 + 2*sumI (pay v) := by
    have hh := Active.Modular.restrict h i v
    have := even0 hh
    by_cases e : C (restrictList A i v) 0 = 0
    · have hp : sumI (fun j => Y A i j v) % 2 = 1 := by
        rw [sumY]
        have := Mallow.low hh
        omega
      obtain ⟨j,hj⟩ := find_odd _ hp
      have ge := sumI_ge (pay v) j
      rw [show pay v j = 1 by simp [pay,serves,e,hj]] at ge
      omega
    omega
  change 6 ≤ C A 0 + 2*Xi A i + 2*sumI (fun j => pay 0 j + pay 1 j + pay 2 j)
  rw [sumI_add,sumI_add]
  have eq := empty_faces A i
  simp only [sum3] at eq
  have := cost 0
  have := cost 1
  have := cost 2
  omega

def capacity (j p : Nat) : Nat := if j+p<3 then 0 else (j+2*p)/3

def toll (a i j p r : Nat) : Nat :=
  if a ≤ 2 ∧ i=0 ∧ j=0 ∧ p=3 ∧ a+2*r < 6 then 0 else capacity j p

private theorem cell {p x : Nat} (no : p=0 → x≠1) :
    3*serves p x ≤ x := by
  unfold serves; split <;> omega

theorem capacity_le (h : Modular A) {i j : Fin (d+1)} (ne : i ≠ j) :
    votes A i j ≤ capacity (Xi A j) (Xij A i j) := by
  have hs := Y_sum A i j ne
  simp only [votes,sum3] at hs ⊢
  have hc (v) := cell (nonunit h i j v)
  have := hc 0
  have := hc 1
  have := hc 2
  unfold capacity
  split
  · have := Y_cap A i j ne 0
    have := Y_cap A i j ne 1
    have := Y_cap A i j ne 2
    omega
  omega

theorem witness (h : Modular A) {i j : Fin (d+1)} (pos : 0 < votes A i j) :
    ∃ v, C (restrictList A i v) 0 = 0 ∧ 3 ≤ Y A i j v := by
  apply Classical.byContradiction
  intro no
  have no' (v) : serves (C (restrictList A i v) 0) (Y A i j v) = 0 := by
    unfold serves
    split
    · rename_i e
      have := nonunit h i j v e.1
      exact False.elim (no ⟨v,e.1,by omega⟩)
    rfl
  simp [votes,sum3,no'] at pos

theorem reverse_bound (h : Modular A) {i j : Fin (d+1)} (ne : i ≠ j)
    (hi : Xi A i = 0) (hj : Xi A j = 0) (eq : Xij A i j = 3)
    (back : 0 < votes A j i) (v : Fin 3) : Y A i j v ≤ 2 := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨w,e,g⟩ := witness h back
    apply Nat.le_of_not_gt
    intro p
    have := reverse_three h (Ne.symm ne) hj hi e g p
    rw [Xij_symm] at this
    omega

theorem charge (h : Modular A) {i j : Fin (d+1)} (ne : i ≠ j)
    {r : Nat} (rest : sumI (votes A j) ≤ votes A j i + r) :
    votes A i j ≤ toll (C A 0) (Xi A i) (Xi A j) (Xij A i j) r := by
  unfold toll
  split
  · rename_i te
    have := required h j
    have b := reverse_bound h ne te.2.1 te.2.2.1 te.2.2.2.1 (by omega)
    apply Nat.le_of_not_gt
    intro p
    obtain ⟨v,_,q⟩ := witness h p
    have := b v
    omega
  exact capacity_le h ne

end Ternary.Nettle
