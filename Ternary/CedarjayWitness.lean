import Ternary.CedarjayJoint

/-! A remaining obstruction must fail both tests on the same two axes. -/
namespace Ternary.Cedarjay
open Cycle Lift
set_option maxHeartbeats 7550000
set_option maxRecDepth 7556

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

theorem obstruction {L : List (Box d)} (c : Double L) (n : L.length≤2^d) :
    ∃ i j, i<j ∧ ¬MatrixAt (fun b => b∈L) i j ∧ ¬Vanishes L i j ∧
      ∀ a b, ¬Locked L i j a b := by
  obtain ⟨i,j,r,m,v⟩ := Cometjay.obstruction c n
  refine ⟨i,j,r,m,v,?_⟩
  intro a b f
  have t := (Flowjay.test (k:=2) c (Fin.ne_of_lt r) f).resolve_left v
  have p := Nat.two_pow_pos d
  omega

theorem full_cost {L : List (Box d)} (c : Double L) {i j : Fin d} (n : i≠j)
    {a b : Hue} (s : Locked L i j a b) (x : Weights d)
    (v : coeff L i j a b x≠0) :
    ∀ y z, (y=a ↔ z=b) → ((2^d : Nat) : Int)≤4*size L i j y z := by
  have w := normalize (k:=2) c n s.sync s.diff x
  have u : coeff L i j a b (origin d)≠0 := by
    intro p
    rw [w,p,Int.mul_zero] at v
    exact v rfl
  exact fun _ _ h => Wavejay.large (k:=2) c n s u h

end Ternary.Cedarjay
