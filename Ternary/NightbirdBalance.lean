import Ternary.NightbirdCosts

/-! A defect inequality for every frame. -/
namespace Ternary.Nightbird
open Cycle Lift
set_option maxHeartbeats 6580000
set_option maxRecDepth 6586

open Rustywing Amberwing Greenbrow
variable {d : Nat} {b : Tile} {L : List Tile}

theorem summed (h : 1 ≤ d) (L : List Tile) :
    2*(L.map faces).sum + 2^d*(L.map (pureCost d)).sum + 4*(L.map specialCost).sum ≤
    4*L.length + 2^d*(L.map corners).sum + (L.map (loss d)).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have t := local_bound h b
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]
    omega

theorem balance (h : 1 ≤ d) (e : Exact d L) :
    6*2^d + 2^d*(L.map (pureCost d)).sum + 4*(L.map specialCost).sum ≤
    4*L.length + (L.map (loss d)).sum := by
  obtain ⟨q,r⟩ := credits e
  have t := summed h L
  rw [q,r] at t
  omega

theorem no_loss (e : ∀ b∈L, b.length=d) (s : ∀ b∈L, Simple b) :
    (L.map (loss d)).sum = 0 := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.map_cons,List.sum_cons,loss_zero (e b (by simp)) (s b (by simp)),Nat.zero_add]
    exact ih (fun a k => e a (List.mem_cons_of_mem _ k))
      (fun a k => s a (List.mem_cons_of_mem _ k))

theorem simple_balance (h : 1 ≤ d) (e : Exact d L) (s : ∀ b∈L, Simple b) :
    6*2^d + 2^d*(L.map (pureCost d)).sum + 4*(L.map specialCost).sum ≤ 4*L.length := by
  have t := balance h e
  rw [no_loss e.1 s,Nat.add_zero] at t
  exact t

theorem lower {A : List (Box d)} (h : 1 ≤ d) (u : Double A)
    (s : ∀ b∈A, Simple (unpack b)) : 3*2^d ≤ 2*A.length := by
  have p : ∀ b∈rows A, Simple b := by
    intro b k
    obtain ⟨a,v,rfl⟩ := List.mem_map.mp k
    exact s a v
  have t := simple_balance h (of_cover u) p
  rw [count_rows] at t
  omega

theorem counter {A : List (Box d)} (h : 1 ≤ d) (u : Double A)
    (s : A.length < 2^d) :
    2*2^d+4 ≤ ((rows A).map (loss d)).sum := by
  have t := balance h (of_cover u)
  rw [count_rows] at t
  omega

end Ternary.Nightbird
