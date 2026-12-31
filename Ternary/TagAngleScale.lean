import Ternary.TagObstructionPattern

/-! A square gives a constant multiple of three on the common table. -/
namespace Ternary.TagAngle
open Cycle Lift
set_option maxHeartbeats 8050000
set_option maxRecDepth 8056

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
open TagExterior (value plane)
open Bronzejay (Balanced Twice pair_only)
open Clayjay (Thin Avoid Block)
open Limetail (Match banned distinct)
open TagPairs (occ)
open TagAssign (piece inj)
open TagMass (total)
open TagFlat (Synchronized)
open TagObstruction (Pattern)
theorem scale {g : Tables d} {i j : Fin d} {u v : Six} {k : Int}
    (p : Pattern g i j u v k) (y : Bits d) : bend (total g) i j y= -3*k := by
  let f := fun s => bend (g s) i j y
  have n (s : Six) (a : s≠u) (b : s≠v) : f s+k=0 := by
    unfold f
    rw [p.corner s a b]
    omega
  have m := two p.ne (fun s => f s+k) n
  have r : f u+f v=k := p.pair y
  have a : int6 (fun _ => k)=6*k := by simp only [int6]; omega
  rw [plus,a] at m
  rw [TagMass.difference]
  change int6 f=_
  omega

def Quad (f : Bits d → Nat) :=
  ∀ i j : Fin d, i≠j → ∀ x y, bend f i j x=bend f i j y

def Linear (f : Bits d → Nat) :=
  ∀ i j : Fin d, i≠j → ∀ x, bend f i j x=0

end Ternary.TagAngle
