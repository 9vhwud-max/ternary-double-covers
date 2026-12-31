import Ternary.TagMapCapture

/-! A nonzero third difference leaves a unit in every cube. -/
namespace Ternary.TagInduction
open Cycle Lift
set_option maxHeartbeats 7870000
set_option maxRecDepth 7876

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
open TagBlock (Link)
open TagExterior (Square value plane)
open TagGap (DoubleCell)
open TagSymmetry (opposite paired Solo Exclusive)
open TagRelation (Moves Shape)
open TagChoice (third read3 signs determined)
open TagRank (Locked)
open TagHeavy (active_point four_plus extra)
open TagMap (Triple)
open Sandjay (along)
def cube (f : Bits d → Nat) (i j l : Fin d) :=
  along l (along j (along i f))

theorem scale (f : Bits d → Nat) (i j l : Fin d) :
    area (cube f i j l)=8*area f := by
  rw [cube,Sandjay.axis,Sandjay.axis,Sandjay.axis]
  omega

theorem lower (f : Bits d → Nat) (i j l : Fin d) (x : Bits d) :
    third f i j l x ≤ (cube f i j l x : Int) ∧
    -third f i j l x ≤ (cube f i j l x : Int) := by
  unfold third bend slope cube along
  omega

theorem floor_one {g : Tables d} {i j l : Fin d}
    (a : Locked g i j l) (s : Six) (x : Bits d) :
    1≤cube (g s) i j l x := by
  obtain ⟨z,n,p⟩ := a s
  have b := lower (g s) i j l x
  rw [p] at b
  omega

theorem weight (f : Bits d → Nat) (k : Nat) (e : ∀ x, k≤f x) :
    k*2^d≤area f := by
  have m := mono (fun _ => k) f e
  rwa [Marshjay.const,Nat.mul_comm] at m

theorem base {g : Tables d} {i j l : Fin d}
    (a : Locked g i j l) (s : Six) : 2^d≤8*area (g s) := by
  have b := weight _ _ (floor_one a s)
  rwa [scale,Nat.one_mul] at b

end Ternary.TagInduction
