import Ternary.TagSplitTransfer

/-! The slot projection is thin on both sides. -/
namespace Ternary.TagPairs
open Cycle Lift
set_option maxHeartbeats 7990000
set_option maxRecDepth 7996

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
def occ (W : Atlas d) (i j : Fin d) (a b : Hue) :=
  ∃ t, W t i=a ∧ W t j=b

theorem row {W : Atlas d} (h : Balanced W) (i j : Fin d) (a : Hue) :
    ∃ b, ¬occ W i j a b := by
  obtain ⟨u,v,_,p⟩ := pair_only (h i) a
  obtain ⟨b,r,s⟩ := Rosejay.third (W u j) (W v j)
  refine ⟨b,?_⟩
  rintro ⟨t,m,e⟩
  rcases (p t).mp m with rfl|rfl
  · exact r e.symm
  exact s e.symm

theorem thin {W : Atlas d} (h : Balanced W) (i j : Fin d) : Thin (occ W i j) := by
  refine ⟨row h i j,?_⟩
  intro b
  obtain ⟨a,e⟩ := row h j i b
  exact ⟨a,fun ⟨s,u,v⟩ => e ⟨s,v,u⟩⟩

theorem dichotomy {W : Atlas d} (h : Balanced W) (i j : Fin d) :
    Avoid (occ W i j) ∨ ∃ a b, Block (occ W i j) a b :=
  Clayjay.alternative (thin h i j)

end Ternary.TagPairs
