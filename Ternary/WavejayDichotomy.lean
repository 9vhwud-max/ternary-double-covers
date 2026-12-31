import Ternary.WavejaySupport

/-! Zero aggregate or large cost on every allowed cell. -/
namespace Ternary.Wavejay
open Cycle Lift
set_option maxHeartbeats 7530000
set_option maxRecDepth 7536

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

theorem zero {L : List (Box d)} (h : ∀ t, tally L t=k)
    {i j : Fin d} (r : i≠j) {a b : Hue} (s : Locked L i j a b)
    (v : coeff L i j a b (origin d)=0) : Vanishes L i j := by
  apply Swiftjay.clear s.gap
  intro x y z
  by_cases p : x=a ↔ y=b
  · have m := sign_choice h r s.sync p z
    rw [normalize h r s.sync s.diff z,v,Int.mul_zero] at m
    omega
  exact forbidden s.sync p _

theorem large {L : List (Box d)} (h : ∀ t, tally L t=k)
    {i j : Fin d} (r : i≠j) {a b : Hue} (s : Locked L i j a b)
    (v : coeff L i j a b (origin d)≠0) {x y : Hue} (p : x=a ↔ y=b) :
    ((2^d : Nat) : Int)≤4*size L i j x y := by
  obtain ⟨g,l,u⟩ := binary (s.gap x y)
  have m := sign_choice h r s.sync p (halves g)
  have n := normalize h r s.sync s.diff (halves g)
  have q : 4*coeff L i j a b (halves g)=
      ((2^d : Nat) : Int)*coeff L i j a b (origin d) := by
    rw [n,←Int.mul_assoc,Reefjay.scale r]
  have e := congrArg Int.natAbs q
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at e
  have t := Nat.mul_le_mul_left (2^d) (show 1≤(coeff L i j a b (origin d)).natAbs by omega)
  rw [Nat.mul_one,←e] at t
  change 2^d≤4*(coeff L i j a b (halves g)).natAbs at t
  omega

end Ternary.Wavejay
