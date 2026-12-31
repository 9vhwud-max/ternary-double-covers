import Ternary.LadybirdProfiles

/-! An exponential penalty for avoiding monochromatic point boxes. -/
namespace Ternary.Cloudlark
open Cycle Lift
set_option maxHeartbeats 6710000
set_option maxRecDepth 6716

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing Ladybird
variable {d : Nat} {L : List Tile}

theorem barrier (u : LowCorners d L) (w : 6 ≤ d) :
    target d ≤ 5*(L.map specialCost).sum := by
  by_cases n : target d ≤ 5*(L.map specialCost).sum
  · exact n
  have toLarge {i j k : Nat} (p : Good d i j k) :
      Large d (L.map specialCost).sum i j k := by
    obtain ⟨v,q,r⟩ := p
    exact ⟨v,q,by omega⟩
  obtain ⟨p,q,r,s⟩ := profiles d w
  have m : h d+j d=d := by unfold j h; omega
  exact (four u m (toLarge p) (toLarge q) (toLarge r) (toLarge s)).elim

theorem exponential (w : 6≤d) (x : Exact d L) (y : Symmetric L)
    (p : (L.map (pureCost d)).sum ≤ 1) :
    15*2^d + 2*target d ≤ 10*L.length := by
  have t : 5 ≤ d := by omega
  have c := simple_balance (by omega) x (fun _ k => simple (shape t x y k))
  have z := barrier ⟨t,x,y,p⟩ w
  omega

theorem linear_gap (d : Nat) (g : 6 ≤ d) : 8*d ≤ 2^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases m : 6 ≤ d
    · have z := ih m
      rw [Nat.pow_succ]
      omega
    have : d=5 := by omega
    subst d
    decide

theorem few_gap (w : 6≤d) (x : Exact d L) (y : Symmetric L)
    (p : (L.map (pureCost d)).sum ≤ 1) : 2*2^d+d < L.length := by
  have z := exponential w x y p
  have v := linear_gap d w
  have u : 1 ≤ 3^(d/12) := Nat.pow_le_pow_right (by decide : 0<3) (Nat.zero_le (d/12))
  have k := Nat.mul_le_mul_left (4*2^d) u
  unfold target at z
  omega

end Ternary.Cloudlark
