import Ternary.TagCountingEmit

/-! A six-slot exact table in three dimensions costs at least eleven. -/
namespace Ternary.TagCounting
open Cycle Lift
set_option maxHeartbeats 7910000
set_option maxRecDepth 7916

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
open TagInduction (cube scale floor_one base weight cube_pay square_pay)
open TagCritical (Apart move2)
open TagFamily (Pinned)
theorem surj (x : Point d) : ∃ y : Colors d, Snowjay.input y=x := by
  induction d with
  | zero => exact ⟨fun i => Fin.elim0 i,rfl⟩
  | succ d ih =>
    obtain ⟨y,e⟩ := ih x.2
    have v : cut (grow x.1 y)=y := by funext i; exact tail _ _ _
    exact ⟨grow x.1 y,by rw [Snowjay.input,start,v,e]; rfl⟩

theorem realize (W : Atlas d) (g : Tables d) (h : Exact W g) : Realized d (bill g) := by
  let L := fun t => emit (W t) (g t)
  refine ⟨L 0 ++ L 1 ++ L 2 ++ L 3 ++ L 4 ++ L 5,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := surj x
    simp only [count_join,L,works]
    exact h y
  simp only [List.length_append,L,cost,bill,sum6]

theorem eleven (W : Atlas 3) (g : Tables 3) (h : Exact W g) : 11≤bill g := by
  obtain ⟨L,b,e⟩ := realize W g h
  rw [←e]
  exact Chart.cert3.sound b

end Ternary.TagCounting
