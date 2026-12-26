import Ternary.WarblerClip

/-! A near-quadratic aggregate directional fee criterion. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- The count z of effective directions may approach k with a loss of
order square root of k, with no dependence on the fee distribution. -/
theorem many {A : List Nat} {m z : Nat} {x : Nat → Nat}
    (h : 5 * sqLoss A m x < 7*(m*m))
    (lo : z ≤ A.length) (gap : 7*A.length ≤ 5*((A.length-z)*(A.length-z))) :
    z*m ≤ total A (clip m x) := by
  have y := loss_total h
  have k := Nat.mul_le_mul_right (m*m) gap
  have c := clip_split A m x
  have b : total A (loss m x) ≤ (A.length-z)*m := by
    apply Nat.le_of_not_gt
    intro v
    have t := Nat.mul_lt_mul_of_pos_left (Nat.mul_self_lt_mul_self v)
      (show (0:Nat)<5 by decide)
    dsimp only at y
    grind
  rw [Nat.sub_mul] at b
  have e := Nat.mul_le_mul_right m lo
  omega

theorem buy {m T z S F P : Nat} (pm : 0 < m) (v : z*m ≤ S)
    (y : T*S*S ≤ 2*m*F*P) (c : 2*m*F ≤ z*z*m+4*F) :
    T*m ≤ 2*T+P ∨ F=0 := by
  by_cases zf : F=0
  · exact Or.inr zf
  left
  have a := Nat.mul_le_mul_left T (Nat.mul_le_mul v v)
  have b := Nat.mul_le_mul_right (T*m) c
  have e : 0 < 2*m*F := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ e
  grind

def Aggregate (L : List (Item d)) (r : Point d) (b : Box d) :=
  let k := bridges r b
  let m := 2^k
  let F := total (axes r b) (peak L r b)
  ∃ z, z ≤ k ∧ 7*k ≤ 5*((k-z)*(k-z)) ∧ 2*m*F ≤ z*z*m+4*F

theorem aggregate_payment (t : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0)
    (p : units a = 1) (e : Aggregate L r a.1) :
    2^d*2^(bridges r a.1) ≤ 2^d*2+total L (share r a.1) := by
  obtain ⟨z,lo,gap,c⟩ := e
  have u := square_bound t ha h p
  have v := many (z:=z) u (by rw [axes_len]; exact lo) (by rw [axes_len]; exact gap)
  have y := clip_total (2^(bridges r a.1)) (flow L r a.1)
    (fun i (_ : i ∈ axes r a.1) => Nat.le_of_eq (peak_exact L r a.1 i).symm)
  rcases buy (Nat.pow_pos (by decide)) v y c with s|s
  · rw [Nat.mul_comm (2^d) 2]
    exact Nat.le_trans s (Nat.add_le_add_left (cash (quote_rates L r a.1)) _)
  · have u : bridges r a.1 = 0 := by
      rw [← axes_len]
      by_cases b : (axes r a.1).length = 0
      · exact b
      have x := total_le (axes r a.1) (fun _ => 1) (peak L r a.1)
        (fun i _ => (peak_covers _ _ _).1 i)
      rw [total_const,s] at x
      omega
    rw [u,Nat.pow_zero]; omega

end Ternary.Warbler
