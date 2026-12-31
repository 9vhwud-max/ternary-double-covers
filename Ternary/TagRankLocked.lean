import Ternary.TagRankRigid

/-! A moving square locks all six third differences to nonzero integers. -/
namespace Ternary.TagRank
open Cycle Lift
set_option maxHeartbeats 7840000
set_option maxRecDepth 7846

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
def Locked (g : Tables d) (i j l : Fin d) :=
  ∀ s, ∃ z, z≠0 ∧ ∀ x, third (g s) i j l x=z

theorem rigid {W : Atlas d} {g : Tables d} {i j l : Fin d} {t : Six}
    (f : Full W) (h : Exact W g) (r : Link W g t i j) (p : Moves W g t i j l) :
    Locked g i j l := by
  obtain ⟨u,v,c⟩ := TagGap.pair h r
  have m := TagRelation.shape f h r c p
  obtain ⟨y,n⟩ := witness p
  intro s
  refine ⟨read3 W g i j l s y,?_,?_⟩
  · rw [signs h r c m]
    split <;> omega
  intro x
  have z : third (g s) i j l x=read3 W g i j l s (paint (W s) x) := by
    simp only [read3,observe_paint]
  rw [z,signs h r c m,signs h r c m s y,fixed f h r c m _ y]

theorem different {W : Atlas d} {g : Tables d} {i j l : Fin d} {t : Six}
    (f : Full W) (h : Exact W g) (r : Link W g t i j) (p : Moves W g t i j l) :
    ¬Exclusive W l := by
  obtain ⟨u,v,c⟩ := TagGap.pair h r
  exact TagRelation.not_end (TagRelation.shape f h r c p)

end Ternary.TagRank
