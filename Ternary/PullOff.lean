import Ternary.TripleCap

/-! Moving a rank-two incidence in a single section back into the common
rank-three support table, with the central direction excluded. -/
namespace Ternary.Joint
open Lower Chart

variable {d : Nat}

theorem deg2 (L : List (Box d)) (i : Fin d) :
    sumI (Xij L i) = total L (fun x => if pairs x = 2 then isPair (axis x i) else 0) := by
  let g (x : Box d) (i : Fin d) := if pairs x = 2 then isPair (axis x i) else 0
  have part (x : Box d) (i : Fin d) :
      sumI (fun j => if j=i then 0 else g x i * isPair (axis x j)) = g x i := by
    have e : (fun j => (if j=i then 0 else g x i * isPair (axis x j)) +
        g x i * (if j=i then 1 else 0)) = (fun j => g x i * isPair (axis x j)) := by
      funext j
      by_cases hj : j=i
      · subst j
        unfold g
        cases axis x i <;> simp [isPair]
      · simp [hj]
    have hs := congrArg sumI e
    rw [sumI_add, sumI_mul, sumI_delta, sumI_mul, sumI_pairs] at hs
    by_cases he : pairs x = 2
    · rw [he] at hs; omega
    · have : g x i = 0 := by simp [g,he]
      simp [this,sumI_zero]
  have ea (i : Fin d) : Xij L i = fun j => total L
      (fun x => if j=i then 0 else g x i * isPair (axis x j)) := by
    funext j
    by_cases he : i=j
    · subst j; simp [Xij,total_const]
    · simp [Xij,he,Ne.symm he,g]
      apply congrArg (total L); funext x; split <;> simp
  rw [ea,sumI_swap]
  exact congrArg (total L) (funext (fun x => part x i))

theorem erase_one (a : Fin d → Nat) (s : Fin d) :
    sumI (fun k => if k=s then 0 else a k) + a s = sumI a := by
  have e : (fun k => (if k=s then 0 else a k) + a s*(if k=s then 1 else 0)) = a := by
    funext k; by_cases h : k=s <;> simp [h]
  have := congrArg sumI e
  rwa [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at this

theorem pull_off {L : List (Box 9)} {s i j : Fin 9} {v : Fin 3}
    {s' j' : Fin 8} (hji : j ≠ i) (hsj : j' ≠ s')
    (hs : ∀ x : Box 9, axis (shrink x i) s' = axis x s)
    (hj : ∀ x : Box 9, axis (shrink x i) j' = axis x j)
    (hfull : sumI (Xij L j) = Xij L j i) :
    sumI (fun k => if k=s' then 0 else Xij (restrictList L i v) j' k) ≤
      off3 L i j s := by
  have ht := erase_one (Xij (restrictList L i v) j') s'
  suffices hu : sumI (Xij (restrictList L i v) j') + Xij L j i ≤
      Xij (restrictList L i v) j' s' + off3 L i j s + sumI (Xij L j) by omega
  rw [deg2,deg2,Xij,ite_eq_right hji,Xij,ite_eq_right hsj,off3]
  simp only [restrict_total, ← total_plus]
  apply total_le
  intro x _
  rw [hs,hj,pairs_shrink x i]
  have hv : (axis x i).hit v ≤ 1 := by cases axis x i <;> simp [Side.hit] <;> split <;> omega
  cases hi : axis x i <;> cases hj : axis x j <;> cases hs : axis x s <;>
    simp [hi,isPair] at hv ⊢ <;> grind

end Ternary.Joint
