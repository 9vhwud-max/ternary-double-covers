import Ternary.SkuaShare

/-! Removing the live-direction factor without paying another penalty. -/
namespace Ternary.Skua
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

theorem ordered {k s p q : Nat} (h : s ≤ k) (g : p ≤ q) :
    k*p+s*q ≤ s*p+k*q := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  have := Nat.mul_le_mul_left a g
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem uncouple (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    (3*J.length+2)*spent L J v + 2*(useAt L J v * fund L J v) ≤
    2*(useAt L J v * spent L J v) + (3*J.length+2)*fund L J v := by
  rw [←Nat.mul_assoc 2,←Nat.mul_assoc 2 (useAt L J v) (spent L J v)]
  by_cases e : 2*useAt L J v ≤ 3*J.length+2
  · exact ordered e (Nat.le_trans (Nat.mul_le_mul_right _ e) (Nat.le_add_right _ _))
  have hw : weak L J v=0 := by
    unfold weak gap
    split <;> omega
  have ht : fund L J v ≤ spent L J v := by
    rw [fund,hw,Nat.add_zero]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_comm,Nat.add_comm (2*useAt L J v*spent L J v)]
  exact ordered (by omega) ht

/-- The aggregate is unweighted in the number of live directions,
even though the line comparison has one copy for each direction. -/
theorem funded (P Q : Nat) (h : Double L) (hj : J.Nodup) (hij : J⊆I)
    (c : Window d) :
    panel P Q I c (spent L J) ≤
      (3*J.length+2)*panel P Q I c (storm L)+panel P Q I c (weak L J) := by
  have he := funded_weight P Q h hj hij c
  have hr := panel_le P Q I c (fun v _ => uncouple L J v)
  rw [panel_plus,panel_plus,panel_mul,panel_mul,panel_mul,panel_mul] at hr
  have hx : panel P Q I c (fund L J) =
      (3*J.length+2)*panel P Q I c (storm L)+panel P Q I c (weak L J) := by
    unfold fund
    rw [panel_plus,panel_mul]
  rw [←hx]
  apply Nat.le_of_mul_le_mul_left _ (show 0<3*J.length+2 by omega)
  omega

end Ternary.Skua
