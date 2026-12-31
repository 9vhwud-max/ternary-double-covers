import Ternary.TagMapCost

/-! A small budget turns any active link into a locked triple. -/
namespace Ternary.TagMap
open Cycle Lift
set_option maxHeartbeats 7860000
set_option maxRecDepth 7866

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
theorem must_move {W : Atlas d} {g : Tables d} {i j : Fin d} {t : Six}
    (h : Exact W g) (r : Link W g t i j) (n : bill g≤2^d) :
    ∃ l, Moves W g t i j l := by
  apply Classical.byContradiction
  intro p
  have a := nowhere r (fun l m => p ⟨l,m⟩)
  obtain ⟨u,v,c⟩ := TagGap.pair h r
  have b := four_plus g c.edge (2^d) 4 (solo_cost h r c a)
  have e := extra h r c
  omega

structure Triple (W : Atlas d) (g : Tables d) (i j l : Fin d) : Prop where
  ne : i≠j
  fst : Exclusive W i
  snd : Exclusive W j
  mid : ¬Exclusive W l
  lock : Locked g i j l

theorem capture {W : Atlas d} {g : Tables d} {i j : Fin d} {t : Six}
    (f : Full W) (h : Exact W g) (r : Link W g t i j) (n : bill g≤2^d) :
    ∃ l, Triple W g i j l := by
  obtain ⟨l,p⟩ := must_move h r n
  have a := TagSymmetry.ends h r
  exact ⟨l,r.ne,a.1,a.2,TagRank.different f h r p,TagRank.rigid f h r p⟩

end Ternary.TagMap
