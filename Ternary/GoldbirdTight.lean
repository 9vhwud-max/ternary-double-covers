import Ternary.PipetteComplete

/-! Every occurrence in a close invariant cover is canonical. -/
namespace Ternary.Goldbird
open Cycle Lift
set_option maxHeartbeats 6780000
set_option maxRecDepth 6786

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing Waterdove Chinwing Plumelet Skyrunner Antwing Pipette
variable {d : Nat} {L : List Tile} {b : Tile} {x y : Pt}



theorem tight (h : 1 ≤ x.length) (u : (L.map (tests x)).sum=sumAt L x)
    (v : b∈L) : tests x b = inc b x := by
  have a : ∀ A : List Tile, (A.map (tests x)).sum ≤ sumAt A x := by
    intro A
    induction A with
    | nil => exact Nat.le_refl _
    | cons t A ih => exact Nat.add_le_add (tests_le h t) ih
  induction L with
  | nil => cases v
  | cons t L ih =>
    rw [List.map_cons,List.sum_cons,at_cons] at u
    have m := a L
    have k := tests_le h t
    rcases List.mem_cons.mp v with rfl|q
    · omega
    · exact ih (by omega) q

theorem paint_flat (a : Hue) (x : Pt) : Canonical (paint a x) := by
  refine ⟨a,?_⟩
  intro s k
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp k
  exact paint_tag a i

theorem only (v : Close d L) (p : b∈L) : Canonical b := by
  obtain ⟨x,m,n⟩ := inhabit b
  have e := m.trans (v.cover.1 b p)
  obtain ⟨u,w⟩ := accounted v.cover v.sym e
  have t := v.dim
  have k := every v ((point_counts x).trans e)
  have j : score d L x = 2 := k
  have r := tight (by omega : 1 ≤ x.length) ((u.trans j).trans w.symm) p
  by_cases q : Canonical b
  · exact q
  have z (i : Hue) : b ≠ paint i x := fun eq => q (eq.symm ▸ paint_flat i x)
  simp [tests,tri,z,n] at r

end Ternary.Goldbird
