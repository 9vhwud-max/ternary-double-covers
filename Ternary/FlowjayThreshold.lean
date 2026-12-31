import Ternary.FlowjayMask

/-! The synchronized projection either cancels or costs five quarters. -/
namespace Ternary.Flowjay
open Cycle Lift
set_option maxHeartbeats 7540000
set_option maxRecDepth 7546

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord MatrixAt)
open Larkjay (put self other same twice swap)
open Greenjay (Weights values mulAll rest rest_eq)
open Reedfin (Tariff outside weight Vanishes)
open Tanglejay (Fair)
variable {d k : Nat}
open Scarletjay (Omits interpolate missing)
open Swiftjay (spot cell bucket amount coeff)
open Darkjay (Lock contrast)
open Inkbird (point)
open Wrenjay (Sees Separates line)
open Glassjay (take_out)
open Nightfinch (origin volume normalize)
open Reefjay (halves size binary)
open Wavejay (Locked forbidden)

theorem lower {L : List (Box d)} (h : ∀ t, tally L t=k)
    {i j : Fin d} (r : i≠j) {a b : Hue} (s : Locked L i j a b)
    (v : coeff L i j a b (origin d)≠0) : 5*2^d≤4*L.length := by
  have m : ∀ x y, ((2^d : Nat) : Int)*mask a b x y≤4*size L i j x y := by
    intro x y
    unfold mask
    split
    · rename_i n
      rw [Int.mul_one]
      exact Wavejay.large h r s v n
    rename_i n
    rw [Reefjay.size,forbidden s.sync n,Int.mul_zero,Int.mul_zero]
    exact Int.le_refl _
  have t := monotone _ _ m
  rw [scale_out,scale_out,five,all_boxes] at t
  omega

theorem test {L : List (Box d)} (h : ∀ t, tally L t=k)
    {i j : Fin d} (r : i≠j) {a b : Hue} (s : Locked L i j a b) :
    Vanishes L i j ∨ 5*2^d≤4*L.length := by
  by_cases e : coeff L i j a b (origin d)=0
  · exact Or.inl (Wavejay.zero h r s e)
  exact Or.inr (lower h r s e)

end Ternary.Flowjay
