import Ternary.TagHeavyAccount

/-! An active double cell costs at least one occurrence. -/
namespace Ternary.TagHeavy
open Cycle Lift
set_option maxHeartbeats 7850000
set_option maxRecDepth 7856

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
theorem priced (f : Bits d → Nat) {i j : Fin d} {x : Bits d}
    (z : bend f i j x≠0) : 0<area f := by
  have q := Rosejay.contrast_count f i j x z
  have p (a b : Bool) := Juniperjay.at_point f (put (put x j a) i b)
  have p1 := p true true
  have p2 := p true false
  have p3 := p false true
  have p4 := p false false
  omega

theorem extra {W : Atlas d} {g : Tables d} {i j : Fin d} {t u v : Six}
    (h : Exact W g) (r : Link W g t i j) (c : DoubleCell W t i j u v) :
    0<area (g u)+area (g v) := by
  obtain ⟨x,n⟩ := active_point r
  have a := paired h r c x
  by_cases b : value W g i j x u=0
  · have p : value W g i j x v≠0 := by omega
    have q := priced _ p
    omega
  have q := priced _ b
  omega

end Ternary.TagHeavy
