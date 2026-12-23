import Ternary.ZincHigh

/-! No set of three sections at a heavy row can also agree with the
transverse differences at the other two rows. -/
namespace Ternary.Zinc
open Lower Chart Joint Wren Yarrow
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096

variable {L : List (Box 5)} {s i j k l : Fin 5}

theorem Locked.col (u : Locked L s) (si : s ≠ i) (hi : deg L i = 6)
    (ij : i ≠ j) (v) : Y L i j v = 0 ∨ Y L i j v = 2 ∨ Y L i j v = 3 := by
  obtain ⟨p,hp⟩ := keep i j ij
  have pick : ∀ p : Fin 4, ∃ q, p ≠ q := by decide +kernel
  obtain ⟨q,ne⟩ := pick p
  obtain ⟨r,t,f⟩ := Joint.frame ne
  rw [one_eq L v ij hp]
  exact ((pattern (restrict_double u.cov i v) f (u.tight i v)
    (.inr ⟨u.blank si v,u.fives si hi v⟩)).2 (u.blank si v)).1

theorem Locked.three (u : Locked L s) (si : s ≠ i) (hi : deg L i = 6)
    (ij : i ≠ j) (v) : Y L i j v ≤ 3 := by
  have := u.col si hi ij v
  omega

theorem Locked.mate (u : Locked L s) (si : s ≠ i) (hi : deg L i = 6) :
    ∃ j, s ≠ j ∧ i ≠ j ∧ Xij L i j = 4 := by
  have y := Y_sum L i s (Ne.symm si)
  simp only [sum3,u.hs,Xij_symm L i s,u.spoke] at y
  obtain ⟨v,hv⟩ : ∃ v, Y L i s v = 0 := by
    apply Classical.byContradiction
    intro hn
    have z (w) : 2 ≤ Y L i s w := by
      have := u.col si hi (Ne.symm si) w
      have e : Y L i s w ≠ 0 := fun t => hn ⟨w,t⟩
      omega
    have := z 0
    have := z 1
    have := z 2
    omega
  obtain ⟨j,odd⟩ := find_odd _ (odd_row u.cov u.a i (u.off i (Ne.symm si)) v)
  have sj : s ≠ j := by intro e; subst j; rw [hv] at odd; contradiction
  have ij : i ≠ j := by intro e; subst j; rw [diag] at odd; contradiction
  refine ⟨j,sj,ij,?_⟩
  have := u.touch si hi sj ij
  have := u.col si hi ij v
  have := u.three si hi ij 0
  have := u.three si hi ij 1
  have := u.three si hi ij 2
  have := Y_cap L i j ij v
  have a := Y_sum L i j ij
  simp only [sum3,u.off j (Ne.symm sj)] at a
  have := u.off j (Ne.symm sj)
  omega

theorem Locked.columns (u : Locked L s) (si : s ≠ i) (hi : deg L i = 6)
    (sj : s ≠ j) (ij : i ≠ j) (four : Xij L i j = 4) (v) :
    Y L i j v = 3 ∨ (Y L i j v = 2 ∧ Y L i s v = 3) := by
  have both (w) : Y L i j w + Y L i s w ≤ 5 := by
    obtain ⟨k,l,f⟩ := complete si sj ij
    have a := sumY L i w
    rw [five_sum f,u.fives si hi] at a
    omega
  have y := Y_sum L i s (Ne.symm si)
  simp only [sum3,u.hs,Xij_symm L i s,u.spoke] at y
  have a := Y_sum L i j ij
  simp only [sum3,u.off j (Ne.symm sj),four] at a
  have z (w) : Y L i s w = 0 ∨ Y L i s w = 3 := by
    have g (t) := no_unit u.cov i s t (u.blank si t)
    have := g 0
    have := g 1
    have := g 2
    rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl <;> omega
  have q (w) : 3*Y L i j w + Y L i s w ≤ 9 := by
    have := u.three si hi ij w
    have := both w
    have := z w
    omega
  have := q 0
  have := q 1
  have := q 2
  have ev : 3*Y L i j v+Y L i s v = 9 := by
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
  have := z v
  omega

private theorem twin {A : List (Box 4)} {p q r t : Fin 4} (h : Double A)
    (a : C A 0 = 0) (b : C A 1 = 5)
    (z : 7*C A 0+6*C A 1+4*C A 2 = 46) (f : Joint.Frame p q r t)
    (x : Xi A p = 3 ∨ (Xi A p = 2 ∧ Xi A q = 3)) :
    Xij A p r = Xij A p t := by
  have main := ((pattern h f z (.inr ⟨a,b⟩)).2 a).2.2
  rcases x with he|⟨he,hq⟩
  · have aux {i j k} (g : Joint.Frame p i j k) : Xij A p i = 0 :=
      ((pattern h g z (.inr ⟨a,b⟩)).2 a).2.2.1 he
    have e1 : Joint.Frame p r q t := by
      obtain ⟨pq,pr,pt,qr,qt,rt,_⟩ := f
      exact frame_intro pr pq pt (Ne.symm qr) rt qt
    have e2 : Joint.Frame p t q r := by
      obtain ⟨pq,pr,pt,qr,qt,rt,_⟩ := f
      exact frame_intro pt pq pr (Ne.symm qt) (Ne.symm rt) qr
    exact (aux e1).trans (aux e2).symm
  exact main.2 he hq

theorem Locked.twins (u : Locked L s) (f : Five s i j k l) (hi : deg L i = 6)
    (four : Xij L i j = 4) : cell L i j k = cell L i j l := by
  obtain ⟨s',j',k',l',hs,hj,hk,hl,g⟩ := remaining f
  obtain ⟨si,sj,_,_,ij,_,_,jk,jl,_⟩ := f
  rw [← cell_eq L hj hk jk,← cell_eq L hj hl jl]
  apply congrArg sum3
  funext v
  have y := u.columns si hi sj ij four v
  rw [one_eq L v ij hj,one_eq L v (Ne.symm si) hs] at y
  exact twin (restrict_double u.cov i v) (u.blank si v) (u.fives si hi v) (u.tight i v) g y

theorem no_lock (u : Locked L s) (c : 10 ≤ C L 2) : False := by
  obtain ⟨i,si,hi⟩ := u.high c
  obtain ⟨j,sj,ij,four⟩ := u.mate si hi
  obtain ⟨k,l,f⟩ := complete si sj ij
  have y := u.twins f hi four
  have eq := exchange L f
  have h6 := hi
  unfold deg at hi
  rw [five_sum f,Xij_symm L i s,u.spoke,show Xij L i i = 0 by simp [Xij]] at hi
  obtain ⟨_,_,sk,sl,_,ik,il,_⟩ := f
  rw [u.spoke,u.spoke,u.bar sk,u.bar sl] at eq
  have := u.bill sk
  have := u.bill sl
  have := u.touch si h6 sk ik
  omega

end Ternary.Zinc
