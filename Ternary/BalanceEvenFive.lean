import Ternary.BalanceCubePrice

/-! The common square sum costs at least five units. -/
namespace Ternary.BalanceEven
open Cycle Lift
set_option maxHeartbeats 8100000
set_option maxRecDepth 8106

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open TagMass (total)
open TagJoint (flip)
open TagAngle (Quad Linear)
open TagObstruction (Pattern)
open Bronzejay (Balanced)
open BalanceCore (part spanCost same_sum smaller)
open Sandjay (along)
open BalanceCube (square)
def Floors (f : Six → Nat) (u v : Six) :=
  1≤f u+f v ∧ ∀ s, s≠u → s≠v → 1≤f s

theorem prices {g : Tables d} {i j : Fin d} {u v : Six} {k : Int}
    (p : Pattern g i j u v k) (n : k≠0) (y : Bits d) :
    Floors (fun s => square (g s) i j y) u v := by
  constructor
  · have q := p.pair y
    unfold bend slope at q
    simp only [square,along]
    omega
  intro s a b
  have w := p.corner s a b y
  unfold bend slope at w
  simp only [square,along]
  omega

theorem five {f : Six → Nat} {u v : Six} (r : u≠v) (p : Floors f u v) :
    5≤sum6 f := by
  have b := TagHeavy.four_plus (d:=0) (fun s _ => f s) r 1 1
    (fun s a c => by simpa only [area,Nat.one_mul] using p.2 s a c)
  simp only [area,Nat.one_mul,bill] at b
  change 4+f u+f v≤sum6 f at b
  have := p.1
  omega

end Ternary.BalanceEven
