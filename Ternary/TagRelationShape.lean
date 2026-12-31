import Ternary.TagRelationMoving

/-! A moving column is of type four, one, one and cannot itself be an end. -/
namespace Ternary.TagRelation
open Cycle Lift
set_option maxHeartbeats 7820000
set_option maxRecDepth 7826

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

structure Shape (W : Atlas d) (t u v : Six) (l : Fin d) : Prop where
  common : ∀ s, s≠u → s≠v → W s l=W t l
  a : W t l≠W u l
  b : W t l≠W v l
  c : W u l≠W v l

theorem shape {W : Atlas d} {g : Tables d} {i j l : Fin d} {t u v : Six}
    (f : Full W) (h : Exact W g) (r : Link W g t i j)
    (c : DoubleCell W t i j u v) (m : Moves W g t i j l) :
    Shape W t u v l := by
  have s := agree h r c m
  have d1 (x : Hue) : x=W t l ∨ x=W u l ∨ x=W v l := by
    obtain ⟨w,rfl⟩ := f l x
    by_cases p : w=u
    · exact .inr (.inl (by rw [p]))
    by_cases q : w=v
    · exact .inr (.inr (by rw [q]))
    exact .inl (s w p q)
  obtain ⟨y,p,q⟩ := Rosejay.third (W t l) (W u l)
  obtain ⟨z,b,k⟩ := Rosejay.third (W t l) (W v l)
  have := d1 y
  have := d1 z
  exact ⟨s,by grind,by grind,by grind⟩

theorem not_end {W : Atlas d} {l : Fin d} {t u v : Six}
    (p : Shape W t u v l) : ¬Exclusive W l := by
  intro m
  have a : Solo W u l := by
    intro s e
    by_cases h : s=v
    · subst s;exact Ne.symm p.c
    rw [p.common _ e h]
    exact p.a
  have b : Solo W v l := by
    intro s e
    by_cases h : s=u
    · subst s;exact p.c
    rw [p.common _ h e]
    exact p.b
  exact p.c (congrArg (fun s => W s l) (m u v a b))

end Ternary.TagRelation
