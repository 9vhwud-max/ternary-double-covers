import Ternary.HazelRise

/-! An exact bridge from the two-point case to an isolated centre one dimension higher. -/
namespace Ternary.Hazel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

theorem suspension (h : Double L) (a : C L 0 = 2) (b : C L 1 = 0) :
    ∃ (x : Box d) (R : List (Box d)), pairs x = 0 ∧ C R 3 = C L 3 ∧
      let A := rise x R
      Double A ∧ C A 0 = 0 ∧ C A 1 = 3 ∧
      Xi A 0 = 3 ∧ (∀ i, Xij A 0 i = 0) ∧
      ∀ k, 0 < k → C A (k+1) = C L (k+1) + C L k := by
  obtain ⟨x,R,hx,_,g⟩ := twins h a b
  have same (k : Nat) (hk : 0 < k) : C L k = C R k := by
    unfold C
    rw [g,hx,ite_eq_right (show 0 ≠ k by omega)]
    omega
  have u : C R 0 = 0 := by
    unfold C at a ⊢; rw [g,hx,ite_eq_left rfl] at a; omega
  have r : C R 1 = 0 := (same 1 (by decide)).symm.trans b
  refine ⟨x,R,hx,(same 3 (by decide)).symm,?_,(rise_zero x R).trans u,?_,rise_X x R hx u,rise_Xij x R hx r,?_⟩
  · intro p
    rw [rise_hits]
    have t := h p.2
    change total L (fun y => hit y p.2) = 2 at t
    rwa [g] at t
  · rw [rise_next x R 0 hx,r,u]; rfl
  · intro k hk
    rw [rise_next x R k hx,ite_eq_right (Nat.ne_of_gt hk),Nat.zero_add,same k hk,
        same (k+1) (by omega)]

end Ternary.Hazel
