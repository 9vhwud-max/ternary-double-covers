import Ternary.BabblerSample

/-! Two nonzero low bits can choose a common letter. -/
namespace Ternary.Bustard
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
open Fruitcrow
variable {C : List (Box (d+3))} {P Q : List (Box d)}
  {a b : Fin 3} {x : Point d}

def Glows (A : List (Box d)) := ∃ w, firstBit A w=1

theorem two_letters (p : DoubleSide L) (n : Glows L) :
    ∃ w, firstBit L (some 0,w)+firstBit L (some 1,w)+firstBit L (some 2,w)=2 := by
  obtain ⟨⟨u,w⟩,h⟩ := n
  have z : firstBit L (none,w)=0 := by
    unfold firstBit sheet low;rw [double_sum p];omega
  have y := sum_even L w
  simp only [Greylag.four,cut_def,z] at y
  have := digit L (some 0,w);have := digit L (some 1,w);have := digit L (some 2,w)
  refine ⟨w,?_⟩
  cases u with
  | none => omega
  | some a => rcases show a=0 ∨ a=1 ∨ a=2 by omega with rfl|rfl|rfl <;> omega

theorem fixed_letter {v} (p : Single L v) (n : Glows L) :
    Glows (crop (some v) L) := by
  obtain ⟨⟨u,w⟩,h⟩ := n
  have y : firstBit (crop u L) w=1 := (on_cut L u w).symm.trans h
  rw [still_crop p] at y
  split at y
  · rw [singleton_row p];exact ⟨w,y⟩
  simp [firstBit,sheet,low] at y

theorem meet_letter {U : List (Box (d+1))} (p : DoubleSide L) (n : Glows L)
    (q : DoubleSide U) (m : Glows U) :
    ∃ v, Glows (crop (some v) L) ∧ Glows (crop (some v) U) := by
  obtain ⟨w,r⟩ := two_letters p n
  obtain ⟨z,s⟩ := two_letters q m
  obtain ⟨v,x⟩ := Babbler.transverse (f:=fun i => firstBit L (some i,w))
    (g:=fun i => firstBit U (some i,z)) r s
  have := digit L (some v,w);have := digit U (some v,z)
  exact ⟨v,⟨w,(on_cut _ _ _).symm.trans (by omega)⟩,⟨z,(on_cut _ _ _).symm.trans (by omega)⟩⟩

end Ternary.Bustard
