import Ternary.YarrowPass

/-! Opposite choices on a pair of axes. Allow point boxes elsewhere:
we only need the chosen letter to have point count zero. -/
namespace Ternary.Zinc
open Lower Chart Joint Wren Yarrow
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096

variable {d : Nat}

theorem exit_letter {L : List (Box (d+1))} (h : Double L) (ha : C L 0 ≤ 2)
    {i : Fin (d+1)} (hi : Xi L i = 0) :
    ∃ v j, i ≠ j ∧ C (restrictList L i v) 0 = 0 ∧ 3 ≤ Y L i j v := by
  obtain ⟨v,hv⟩ : ∃ v, C (restrictList L i v) 0 = 0 := by
    have := empty_faces L i
    simp only [sum3] at this
    apply Classical.byContradiction
    intro e
    have t (v) : C (restrictList L i v) 0 ≠ 0 := fun f => e ⟨v,f⟩
    have := t 0
    have := t 1
    have := t 2
    omega
  have hp := low_parity (restrict_double h i v)
  have odd : sumI (fun j => Y L i j v) % 2 = 1 := by rw [sumY]; omega
  obtain ⟨j,hj⟩ := find_odd _ odd
  have ht := no_unit h i j v hv
  refine ⟨v,j,?_,hv,by omega⟩
  intro he
  rw [he,diag] at hj
  contradiction

theorem reverse_three {L : List (Box (d+2))} (h : Double L)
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
  have he := empty_even (restrict_double (restrict_double h i v) k w)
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

theorem alternative {L : List (Box (d+2))} (h : Double L) (ha : C L 0 ≤ 2)
    {i j : Fin (d+2)} (ne : i ≠ j) (hi : Xi L i = 0) (hj : Xi L j = 0)
    (three : Xij L i j = 3) :
    ∃ k, i ≠ k ∧ j ≠ k ∧ (3 ≤ Xi L k+Xij L i k ∨ 3 ≤ Xi L k+Xij L j k) := by
  obtain ⟨v,k,ik,zero,u⟩ := exit_letter h ha hi
  obtain ⟨w,l,jl,_,t⟩ := exit_letter h ha hj
  by_cases jk : j=k
  · by_cases il : i=l
    · subst k l
      have := reverse_three h ne hi hj zero u t
      omega
    exact ⟨l,il,jl,.inr (Nat.le_trans t (Y_cap L _ _ jl w))⟩
  exact ⟨k,ik,jk,.inl (Nat.le_trans u (Y_cap L _ _ ik v))⟩

end Ternary.Zinc
