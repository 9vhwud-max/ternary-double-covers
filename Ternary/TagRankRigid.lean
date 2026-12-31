import Ternary.TagChoiceSigns

/-! Full columns fix the third difference at the anchor. -/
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
theorem fixed {W : Atlas d} {g : Tables d} {i j l : Fin d} {t u v : Six}
    (f : Full W) (h : Exact W g) (r : Link W g t i j) (c : DoubleCell W t i j u v)
    (m : Shape W t u v l) (x y : Colors d) :
    read3 W g i j l t x=read3 W g i j l t y := by
  apply everywhere (read3 W g i j l t) _ x y
  intro k z a b
  obtain ⟨s,e⟩ := f k (alt (W t k) false)
  have n : W t k≠W s k := by rw [e]; exact Ne.symm (away _ _)
  apply Rosejay.force (fun p => read3 W g i j l t (put z k p)) (W t k) (W s k) n
  · intro p q p1 q1
    simp only [read3,see_edit,p1,q1,decide_false]
  intro p q p1 q1
  apply determined h r c m s
  simp only [read3,see_edit,p1,q1,decide_false]

theorem witness {W : Atlas d} {g : Tables d} {i j l : Fin d} {t : Six}
    (z : Moves W g t i j l) : ∃ y, read3 W g i j l t y≠0 := by
  obtain ⟨y,a,b,n⟩ := z
  refine ⟨y,fun e => n ?_⟩
  unfold read3 third at e
  simp only [value,see_edit]
  cases decide (a=W t l) <;> cases decide (b=W t l) <;> omega

end Ternary.TagRank
