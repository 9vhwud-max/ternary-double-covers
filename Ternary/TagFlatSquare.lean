import Ternary.TagMassMissing

/-! The four corners are single and the opposite two tags coincide. -/
namespace Ternary.TagFlat
open Cycle Lift
set_option maxHeartbeats 8030000
set_option maxRecDepth 8036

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
open Limetail (Match banned distinct)
open TagPairs (occ)
open TagAssign (piece inj)
open TagMass (total)
structure Synchronized (W : Atlas d) (i j : Fin d) (a b : Hue) (u v : Six) : Prop where
  ne : u≠v
  row : ∀ s, W s i=a ↔ s=u ∨ s=v
  col : ∀ s, W s j=b ↔ s=u ∨ s=v

theorem sync {W : Atlas d} (h : Balanced W) {i j : Fin d} {a b : Hue}
    (p : Block (occ W i j) a b) : ∃ u v, Synchronized W i j a b u v := by
  obtain ⟨u,v,n,r⟩ := pair_only (h i) a
  refine ⟨u,v,n,r,?_⟩
  intro t
  rw [←r t]
  have q := TagPairs.thin h i j
  constructor
  · intro w
    apply Classical.byContradiction
    intro m
    obtain ⟨x,k⟩ := q.1 (W t i)
    by_cases e : x=b
    · exact k ⟨t,rfl,w.trans e.symm⟩
    exact k (p _ _ m e)
  intro w
  apply Classical.byContradiction
  intro m
  obtain ⟨x,k⟩ := q.2 (W t j)
  by_cases e : x=a
  · exact k ⟨t,w.trans e.symm,rfl⟩
  exact k (p _ _ e m)

theorem lone {W : Atlas d} (h : Balanced W) {i j : Fin d} {a b : Hue}
    (p : Block (occ W i j) a b)
    {s t : Six} (r : W s i≠a) (_c : W s j≠b)
    (e : W t i=W s i) (f : W t j=W s j) : t=s := by
  obtain ⟨k,k1,k2⟩ := Rosejay.third b (W s j)
  obtain ⟨u,y,z⟩ := p _ _ r k1
  have e1 : s≠u := fun b1 => k2 (by rw [←z,b1])
  have e2 : t≠u := fun b1 => k2 (by rw [←z,←b1,f])
  exact Classical.byContradiction fun m =>
    Bronzejay.no_three (h i) m e2 e1 e (e.trans y.symm)

end Ternary.TagFlat
