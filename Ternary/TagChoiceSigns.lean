import Ternary.TagChoiceDerivative

/-! All six slots have the same ternary third difference up to sign. -/
namespace Ternary.TagChoice
open Cycle Lift
set_option maxHeartbeats 7830000
set_option maxRecDepth 7836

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

theorem signs {W : Atlas d} {g : Tables d} {i j l : Fin d} {t u v : Six}
    (h : Exact W g) (r : Link W g t i j) (c : DoubleCell W t i j u v)
    (m : Shape W t u v l) (s : Six) (x : Colors d) :
    read3 W g i j l s x =
      if s=t ∨ s=u ∨ s=v then read3 W g i j l t x else -read3 W g i j l t x := by
  split
  · rename_i a
    rcases a with rfl|rfl|rfl
    · rfl
    · exact (duo h r c m x).1
    exact (duo h r c m x).2
  rename_i a
  have p : s≠t := fun e => a (.inl e)
  have q : s≠u := fun e => a (.inr (.inl e))
  have z : s≠v := fun e => a (.inr (.inr e))
  obtain ⟨b,j1⟩ := show ∃ b, b≠W t l from ⟨_,away _ false⟩
  have k := m.common s q z
  have e1 := opposite h r c p q z (put x l (W t l))
  have e2 := opposite h r c p q z (put x l b)
  have j2 : b≠W s l := by rw [k]; exact j1
  rw [compare W g i j l t x j1,compare W g i j l s x j2,k]
  omega

theorem determined {W : Atlas d} {g : Tables d} {i j l : Fin d} {t u v : Six}
    (h : Exact W g) (r : Link W g t i j) (c : DoubleCell W t i j u v)
    (m : Shape W t u v l) (s : Six) (x y : Colors d)
    (p : read3 W g i j l s x=read3 W g i j l s y) :
    read3 W g i j l t x=read3 W g i j l t y := by
  rw [signs h r c m s x,signs h r c m s y] at p
  split at p <;> omega

end Ternary.TagChoice
