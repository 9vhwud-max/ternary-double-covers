import Ternary.ZincLock

/-! A heavy row has three identical rank-one totals. Its copies force
even multiplicities also on the edges incident to that very row. -/
namespace Ternary.Zinc
open Lower Chart Joint Wren Yarrow
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096

variable {L : List (Box 5)} {s i j k l : Fin 5}

theorem Locked.blank (u : Locked L s) (si : s ≠ i) (v) :
    C (restrictList L i v) 0 = 0 := by
  have := one_cut L i v
  have := u.off i (Ne.symm si)
  have := u.a
  omega

theorem Locked.limit (u : Locked L s) (si : s ≠ i) (v) :
    C (restrictList L i v) 1 ≤ 5 := by
  have e := u.blank si v
  have t := u.tight i v
  have g := seven_axes (restrict_double u.cov i v) e
  have z : C (restrictList L i v) 1 ≤ 5 ∨ C (restrictList L i v) 1 = 7 := by omega
  rcases z with h|h
  · exact h
  have := g h (by decide)
  omega

theorem Locked.bill (u : Locked L s) (si : s ≠ i) :
    width2 L i + 3*deg L i = 30 := by
  have g := width1 L i
  rw [u.off i (Ne.symm si),u.b] at g
  have t := u.tight i
  simp only [sum3,width2,u.blank si] at g t ⊢
  have := t 0
  have := t 1
  have := t 2
  omega

theorem Locked.high (u : Locked L s) (c : 10 ≤ C L 2) :
    ∃ i, s ≠ i ∧ deg L i = 6 := by
  apply Classical.byContradiction
  intro hn
  have p := sumI_mono (fun i => show deg L i + 4*(if i=s then 1 else 0) ≤ 4 by
    by_cases e : i=s
    · simp [e,u.zero]
    simp only [e,ite_false,Nat.mul_zero,Nat.add_zero]
    have g := width1 L i
    simp only [sum3,u.off i e,u.b] at g
    have := u.limit (Ne.symm e) 0
    have := u.limit (Ne.symm e) 1
    have := u.limit (Ne.symm e) 2
    have := u.even i
    have t : deg L i ≠ 6 := fun a => hn ⟨i,Ne.symm e,a⟩
    omega)
  rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at p
  unfold deg at p
  rw [sum_Xij] at p
  change 2*C L 2 + 4 ≤ 20 at p
  omega

theorem Locked.fives (u : Locked L s) (si : s ≠ i) (hi : deg L i = 6) (v : Fin 3) :
    C (restrictList L i v) 1 = 5 := by
  have g := width1 L i
  simp only [sum3,u.off i (Ne.symm si),u.b,hi] at g
  have := u.limit si 0
  have := u.limit si 1
  have := u.limit si 2
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

theorem Locked.avoid (u : Locked L s) (si : s ≠ i) (hi : deg L i = 6)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : Xij L j k % 2 = 0 := by
  obtain ⟨p,hp⟩ := keep i j ij
  obtain ⟨q,hq⟩ := keep i k ik
  have pq : p ≠ q := separate (i:=i) hp hq jk
  obtain ⟨r,t,f⟩ := Joint.frame pq
  have even (v) : Xij (restrictList L i v) p q % 2 = 0 :=
    ((pattern (restrict_double u.cov i v) f (u.tight i v)
      (.inr ⟨u.blank si v,u.fives si hi v⟩)).2 (u.blank si v)).2.1
  obtain ⟨m,hm⟩ := cell_balance L ij ik jk
  rw [← cell_eq L (i:=i) (p:=p) (q:=q) hp hq jk] at hm
  simp only [sum3] at hm
  have := even 0
  have := even 1
  have := even 2
  omega

theorem Locked.touch (u : Locked L s) (si : s ≠ i) (hi : deg L i = 6)
    (sj : s ≠ j) (ij : i ≠ j) : Xij L i j % 2 = 0 := by
  obtain ⟨k,l,f⟩ := complete si sj ij
  have p := u.even j
  unfold deg at p
  rw [five_sum f,Xij_symm L j s,u.spoke,Xij_symm L j i,
    show Xij L j j = 0 by simp [Xij]] at p
  obtain ⟨_,_,_,_,_,ik,il,jk,jl,_⟩ := f
  have := u.avoid si hi ij ik jk
  have := u.avoid si hi ij il jl
  omega

end Ternary.Zinc
