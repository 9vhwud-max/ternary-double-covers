import Ternary.TagExampleExact

/-! Both types of side actually occur for every slot and every coordinate. -/
namespace Ternary.TagLinks
open Cycle Lift
set_option maxHeartbeats 7720000
set_option maxRecDepth 7726

open Rustywing (Hue)
open Waterjay (coord MatrixAt)
open Amberwing (tag)
open Snowjay (word)
open Marshjay (Colors)
open Bronzejay (Six Atlas)
open Stonjay (projection)
open Woodjay (Bias tilt tilt_mass)
open Dawnfinch (total)
open Grayjay (point)
open Copperjay (rowMass BalancedPair Criterion)
variable {d : Nat}
open TagComparison (SquarePlus)
open Pinejay (Connected)
open Dawnfinch (dot sign)
open TagTrial (Both)
open TagExample (W boxes pack belongs tags cover inside balanced)

theorem pair : ∀ t : Six, ∀ j : Fin 4,
    (∃ m : Fin 16, m.val∈TagExample.masks t ∧ coord (pack t m.val) j=.one (W t j)) ∧
    (∃ m : Fin 16, m.val∈TagExample.masks t ∧ coord (pack t m.val) j=.omitOne (W t j)) := by
  decide +kernel

theorem each (i j : Fin 4) (t : Six) :
    Both boxes i j (W t i) (W t j) := by
  obtain ⟨⟨m,u,v⟩,⟨n,p,q⟩⟩ := pair t j
  exact ⟨⟨_,belongs t u,congrFun (tags t m.val) i,v⟩,
    ⟨_,belongs t p,congrFun (tags t n.val) i,q⟩⟩

def Shows (i j : Fin 4) (a b : Hue) :=
  ∀ x y, (x=a ↔ y=b) → ∃ t, W t i=x ∧ W t j=y

theorem side {i j : Fin 4} {a b : Hue} (s : Shows i j a b) :
    SquarePlus (Both boxes i j) a b := by
  intro x y r
  obtain ⟨t,rfl,rfl⟩ := s x y r
  exact each i j t

theorem square {i j : Fin 4} {a b : Hue} (s : Shows i j a b) :
    SquarePlus (projection boxes i j) a b := by
  intro x y r
  obtain ⟨⟨c,u,p,q⟩,_⟩ := side s x y r
  exact ⟨c,u,p,by rw [q]; rfl⟩

end Ternary.TagLinks
