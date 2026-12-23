import Ternary.ZincSwap

/-! Equality in the lifted four-dimensional tariff forces equality in
each of the fifteen actual sections. -/
namespace Ternary.Zinc
open Lower Chart Joint Wren Yarrow
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096

structure Locked (L : List (Box 5)) (s : Fin 5) : Prop where
  cov : Double L
  a : C L 0 = 0
  b : C L 1 = 3
  hs : Xi L s = 3
  off : ∀ i, i ≠ s → Xi L i = 0
  tight : ∀ i v, 7*C (restrictList L i v) 0 + 6*C (restrictList L i v) 1 +
    4*C (restrictList L i v) 2 = 46

variable {L : List (Box 5)} {s i j k l : Fin 5}

theorem lock (h : Double L) (a : C L 0 = 0) (b : C L 1 = 3)
    (e : 3*C L 2 + 2*C L 3 = 48) : ∃ s, Locked L s := by
  obtain ⟨s,hs,off⟩ := Joint.star h a b
  refine ⟨s,h,a,b,hs,off,?_⟩
  let w (i v) := total (restrictList L i v) (fun x => fee4 (pairs x))
  have eq (i v) : w i v = 7*C (restrictList L i v) 0 + 6*C (restrictList L i v) 1 +
      4*C (restrictList L i v) 2 := by
    unfold w
    rw [sum4]
    simp [fee4]
  have low (i v) : 46 ≤ w i v := by rw [eq]; exact first_three (restrict_double h i v)
  have cost : sumI (fun i => sum3 (w i)) = 690 := by
    unfold w
    rw [Yarrow.sections, Xylem.sum5 L (fun k => (5-k)*fee4 k+2*k*fee4 (k-1))]
    change 35*C L 0+38*C L 1+36*C L 2+24*C L 3+0*C L 4+0*C L 5 = 690
    omega
  intro i v
  have t := sumI_mono (fun j => show 138 + (w i v - 46)*(if j=i then 1 else 0) ≤
      sum3 (w j) by
    have := low j 0
    have := low j 1
    have := low j 2
    simp only [sum3]
    by_cases y : j=i
    · subst j
      simp only [ite_true,Nat.mul_one]
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
    simp only [y,ite_false,Nat.mul_zero]; omega)
  rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one,cost] at t
  change 690+(w i v-46) ≤ 690 at t
  rw [← eq]
  have := low i v
  omega

theorem Locked.centre (u : Locked L s) (v : Fin 3) : C (restrictList L s v) 0 = 2 := by
  have t := empty_faces L s
  simp only [sum3,u.a,u.hs] at t
  have y (w) : C (restrictList L s w) 0 ≤ 2 := by
    have := one_cut L s w
    have := empty_even (restrict_double u.cov s w)
    have := u.a
    have := u.hs
    omega
  have := y 0
  have := y 1
  have := y 2
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

theorem Locked.centre_low (u : Locked L s) (v : Fin 3) (p : Fin 4) :
    Xi (restrictList L s v) p = 0 ∧ deg (restrictList L s v) p = 4 := by
  have pick : ∀ p : Fin 4, ∃ q, p ≠ q := by decide +kernel
  obtain ⟨q,ne⟩ := pick p
  obtain ⟨r,t,f⟩ := Joint.frame ne
  have eq := u.centre v
  have y := (pattern (restrict_double u.cov s v) f (u.tight s v) (.inl eq)).1 eq
  unfold deg
  rw [four_sum f,show Xij (restrictList L s v) p p = 0 by simp [Xij],Nat.zero_add]
  exact y

theorem Locked.spoke (u : Locked L s) (i : Fin 5) : Xij L s i = 0 := by
  by_cases e : s=i
  · subst i; simp [Xij]
  obtain ⟨p,hp⟩ := keep s i e
  have z (v) : Y L s i v = 0 := (one_eq L v e hp).trans (u.centre_low v p).1
  have := Y_sum L s i e
  simp only [sum3,z] at this
  omega

theorem Locked.bar (u : Locked L s) (e : s ≠ i) : Zinc.bar L s i = 12 := by
  obtain ⟨p,hp⟩ := keep s i e
  rw [← bar_eq L (i:=s) (j:=i) (p:=p) hp]
  simp only [sum3, fun v => (u.centre_low v p).2]

theorem Locked.zero (u : Locked L s) : deg L s = 0 := by
  unfold deg
  rw [show Xij L s = (fun _ => 0) from funext u.spoke,sumI_zero]

theorem Locked.even (u : Locked L s) (i : Fin 5) : deg L i % 2 = 0 := by
  by_cases e : s=i
  · subst i; rw [u.zero]
  obtain ⟨t,ht⟩ := bar_balance L e
  rw [u.bar e,u.spoke] at ht
  omega

end Ternary.Zinc
