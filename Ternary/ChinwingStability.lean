import Ternary.ChinwingStrict

/-! Each noncanonical occurrence costs an extra half. -/
namespace Ternary.Chinwing
open Cycle Lift
set_option maxHeartbeats 6730000
set_option maxRecDepth 6736

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing Waterdove
variable {d : Nat} {L : List Tile} {b : Tile} {x y : Pt}

theorem charge (t : 5 ≤ d) (e : b.length=d) (v : Shape b) :
    2*faces b + 2^d*pureCost d b + 2*irregular b + 2*specialCost b ≤
       4 + 2^d*corners b := by
  subst d
  by_cases p : Canonical b
  · have u := local_bound (by omega : 1 ≤ b.length) b
    rw [loss_zero rfl (simple v),Nat.add_zero] at u
    rw [irregular,ite_eq_left p]
    omega
  have z := Nat.mul_le_mul_left (2^b.length) (pure_le b.length b)
  have a := strict v t p
  rw [irregular,ite_eq_right p]
  unfold specialCost
  split
  · rename_i q
    rw [all_colours q]
    omega
  omega

theorem list_charge (t : 5 ≤ d) (v : ∀ b∈L, b.length=d ∧ Shape b) :
    2*(L.map faces).sum + 2^d*(L.map (pureCost d)).sum +
    2*(L.map irregular).sum + 2*(L.map specialCost).sum ≤
    4*L.length + 2^d*(L.map corners).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    obtain ⟨m,n⟩ := v b (by simp)
    have k := charge t m n
    have z := ih (fun a q => v a (List.mem_cons_of_mem _ q))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]
    omega

theorem stability (t : 5 ≤ d) (x : Exact d L) (y : Symmetric L) :
    6*2^d + 2^d*(L.map (pureCost d)).sum +
    2*(L.map irregular).sum + 2*(L.map specialCost).sum ≤ 4*L.length := by
  have u := list_charge (L:=L) t (fun b k => ⟨x.1 b k,shape t x y k⟩)
  obtain ⟨p,q⟩ := credits x
  rw [p,q] at u
  omega

theorem near (t : 6 ≤ d) (x : Exact d L) (y : Symmetric L)
    (m : L.length < 2*2^d+d) : (L.map irregular).sum < 2*d := by
  have u := stability (by omega) x y
  rw [Cloudlark.close_corners t x y m] at u
  omega

end Ternary.Chinwing
