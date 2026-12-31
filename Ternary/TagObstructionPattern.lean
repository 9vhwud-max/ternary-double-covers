import Ternary.TagObstructionConstancy

/-! A single signed integer at all six slots on the common Boolean cube. -/
namespace Ternary.TagObstruction
open Cycle Lift
set_option maxHeartbeats 8040000
set_option maxRecDepth 8046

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
open TagFlat (Synchronized)
structure Pattern (g : Tables d) (i j : Fin d) (u v : Six) (k : Int) : Prop where
  ne : u≠v
  pair : ∀ x, bend (g u) i j x+bend (g v) i j x=k
  corner : ∀ s, s≠u → s≠v → ∀ x, bend (g s) i j x= -k

theorem pattern {W : Atlas d} {g : Tables d} (c : Exact W g) (h : Balanced W)
    {i j : Fin d} {a b : Hue} (p : Block (occ W i j) a b) :
    ∃ u v k, Pattern g i j u v k := by
  obtain ⟨u,v,t⟩ := TagFlat.sync h p
  let k := joint W g i j u v (fun _ => 0)
  have e (x : Colors d) : joint W g i j u v x=k := fixed c h p t x _
  refine ⟨u,v,k,t.ne,TagSplit.to_bits (W:=W) e,?_⟩
  intro s m n
  apply TagSplit.single (W:=W)
  intro y
  have r := TagFlat.equation c h p t s m n y
  have j1 := e y
  unfold joint at j1
  omega

end Ternary.TagObstruction
