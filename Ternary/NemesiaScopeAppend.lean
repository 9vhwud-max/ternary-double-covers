import Ternary.NemesiaScopeLists

/-! Subtract one entire exact profile from a longer list. -/
namespace Ternary.NemesiaScope
open Cycle Lift
set_option maxHeartbeats 20470000
set_option maxRecDepth 20476

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}
open NemesiaColumn
variable {Q R : List (Col α)} {q r : Col α} {z : α} {p f g : α → Bool}
variable {P : Nat → Prop}
open NemesiaTrace
open NemesiaSupport
open NemesiaExchange

theorem subtract (h : Grid k Q (Y++Z)) (e : Grid k Q Y) :
    Grid 0 Q Z := by
  induction Q generalizing Y Z with
  | nil =>
    change (Y++Z).length=k at h
    change Y.length=k at e
    change Z.length=0
    rw [List.length_append] at h
    omega
  | cons q Q ih =>
    rw [Grid,level]
    intro t
    have a := section_at h t
    rw [List.filter_append] at a
    exact ih a (section_at e t)

end Ternary.NemesiaScope
