import Ternary.FlowjayThreshold

/-! Projected transport or synchronized, separated cells. -/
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

/-- Different projections of this one list can use different arguments. -/
def Fits (L : List (Box d)) :=
  ∀ i j, i<j → MatrixAt (fun b => b∈L) i j ∨ ∃ a b, Locked L i j a b

theorem choose {L : List (Box d)} (f : Fits L) (c : ∀ t, tally L t=k)
    (n : 4*L.length<5*2^d) : Reedfin.Alternative L := by
  intro i j v
  rcases f i j v with m|⟨a,b,m⟩
  · exact Or.inl m
  exact Or.inr ((Flowjay.test c (Fin.ne_of_lt v) m).resolve_right (Nat.not_le.mpr n))

theorem bound {L : List (Box d)} (f : Fits L) (h : 1≤k) (c : ∀ t, tally L t=k) :
    2^d+(k-1)≤L.length ∨ 5*2^d≤4*L.length := by
  by_cases n : 4*L.length<5*2^d
  · exact Or.inl (Cometjay.joint (choose f c n) h c)
  exact Or.inr (Nat.le_of_not_lt n)

theorem strict {L : List (Box d)} (f : Fits L) (c : Double L) : 2^d<L.length := by
  have t := Nat.two_pow_pos d
  rcases bound f (by decide : 1≤2) c with u|u <;> omega

end Ternary.Cedarjay
