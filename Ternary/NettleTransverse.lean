import Ternary.NettleArms

/-! No transverse realization of either survivor, even when the point
multiplicities are only required to be two modulo four. -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable {L : List (Box 4)} {A : List (Box 3)}

theorem side_data (h : Modular L) (r : remnant (table L)) :
    let B := restrictList L 1
    (∀ v, C (B v) 0 = 0 ∧ Xi (B v) 0 = 0 ∧ Xi (B v) 1 ≤ 4) ∧
    sum3 (fun v => Xi (B v) 2) = 3 ∧ sum3 (fun v => Xij (B v) 0 1) = 3 := by
  have m : total3 (restrictList L 1) =
      Xylem.mass (l410 (table L)) (l411 (table L)) := margins h 1
  have cap (v : Fin 3) : Xi (restrictList L 1 v) 1 ≤
      (add (l410 (table L)) (l411 (table L))).1.2.1 := by
    rw [← freq_one]
    exact Joint.cap L 1 _ v
  have cap4 (v) : Xi (restrictList L 1 v) 1 ≤ 4 := by
    have := cap v
    rcases r with e|e <;> rw [e] at this <;> exact this
  have data : sum3 (fun v => C (restrictList L 1 v) 0) = 0 ∧
      sum3 (fun v => Xi (restrictList L 1 v) 0) = 0 ∧
      sum3 (fun v => Xi (restrictList L 1 v) 2) = 3 ∧
      sum3 (fun v => Xij (restrictList L 1 v) 0 1) = 3 := by
    rcases r with e|e <;> rw [e] at m
    · change total3 (restrictList L 1) = shape 0 0 8 3 3 8 6 10 at m
      simp only [total3,shape,Prod.mk.injEq,P0] at m
      exact ⟨m.1.1.1,m.1.1.2,m.2.1.1,m.1.2.2⟩
    · change total3 (restrictList L 1) = shape 0 0 8 3 3 8 0 13 at m
      simp only [total3,shape,Prod.mk.injEq,P0] at m
      exact ⟨m.1.1.1,m.1.1.2,m.2.1.1,m.1.2.2⟩
  refine ⟨fun v => ⟨?_,?_,cap4 v⟩,data.2.2⟩
  all_goals
    simp only [sum3] at data
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

private theorem middle {p q r : Nat} (h : grid3 0 0 3 0 p q r = true)
    (hq : q ≤ 3) (hr : r ≤ 2) : 3 ≤ p := by
  have test : ∀ i : Fin 3, ∀ j : Fin 4, ∀ k : Fin 3,
      grid3 0 0 3 0 i.val j.val k.val = false := by decide +kernel
  apply Nat.le_of_not_gt
  intro hp
  have := test ⟨p,hp⟩ ⟨q,by omega⟩ ⟨r,by omega⟩
  change grid3 0 0 3 0 p q r = false at this
  rw [h] at this
  contradiction

theorem side_price (h : Modular A) (a : C A 0 = 0) (i : Xi A 0 = 0)
    (j : Xi A 1 ≤ 4) (k : Xi A 2 = 0)
    (u : sum3 (Y A 2 1) ≤ 8) (t : sum3 (Y A 2 0) ≤ 6) : 3 ≤ Xij A 0 1 := by
  have e : Xi A 1 = 3 := by
    have s := Mallow.low h
    rw [← sum_Xi,sum_frame (show Wren.Frame 0 1 2 from by unfold Wren.Frame; decide)] at s
    have := not_one h a 1
    omega
  rw [Y_sum A 2 1 (by decide),Xij_symm A 2 1] at u
  rw [Y_sum A 2 0 (by decide),Xij_symm A 2 0] at t
  have g := test3 h
  rw [raw_view] at g
  simp only [gate3,view,shape,c30,a,i,e,k] at g
  exact middle g (by omega) (by omega)

theorem impossible (h : Modular L) : ¬remnant (table L) := by
  intro r
  obtain ⟨topC,limit⟩ := top_data h r
  have modC := Active.Modular.restrict h 3
  have arms := all_arms modC topC limit
  obtain ⟨s,cs,ps⟩ := side_data h r
  have tax (v : Fin 3) : 6 ≤ 2*Xij (restrictList L 1 v) 0 1 + 3*Xi (restrictList L 1 v) 2 := by
    have hv := Active.Modular.restrict h 1 v
    obtain ⟨a,i,j⟩ := s v
    by_cases e : Xi (restrictList L 1 v) 2 = 0
    · have no (w : Fin 3) : C (restrictList (restrictList L 3 w) 1 v) 0 = 0 := by
        rw [(bridge L v w).2.2]
        have := one_cut (restrictList L 1 v) 2 w
        omega
      obtain ⟨u,t⟩ := arm_price modC arms topC.2.2.2.2.1 v no
      have ea (w) := (bridge L v w).1
      have ed (w) := (bridge L v w).2.1
      simp only [ea,ed] at u t
      have := side_price hv a i j e u t
      omega
    have := not_one hv a 2
    omega
  have := tax 0; have := tax 1; have := tax 2
  simp only [sum3] at cs ps
  omega

end Ternary.Nettle
