import Ternary.SkuaBound

/-! A live direction through a heavy point needs a second heavy section. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

open Skua


/-- Two light degrees on an odd line force all three to be light. -/
theorem two_large (g : Fin 3 → Nat) (l : Nat)
    (hb : ∀ i, 2 ≤ g i ∧ g i < l) (he : ∀ i, g i % 2 = 0)
    (hs : sum3 g = 2*l) (i : Fin 3) (hi : 4 ≤ g i) :
    ∃ j, j ≠ i ∧ 4 ≤ g j := by
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2
  have e0 := he 0; have e1 := he 1; have e2 := he 2
  unfold sum3 at hs
  by_cases h0 : 0 ≠ i ∧ 4 ≤ g 0
  · exact ⟨0,h0⟩
  by_cases h1 : 1 ≠ i ∧ 4 ≤ g 1
  · exact ⟨1,h1⟩
  refine ⟨2,?_⟩
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> omega

theorem twin (h : Double L) {i : Fin d}
    (hl : live L c i = 1) (ht : storm L c = 1) :
    ∃ w, some w ≠ axis c i ∧ storm L (child c i w) = 1 := by
  obtain ⟨p,z,hp,hz,ho,rfl⟩ := parent hl
  have ep := edge_pair L p i
  have ev := even_degrees h p hz i hp
  have eb := degree_bounds _ _ ep ev ho
  simp only [storm,countAt,child_edges L p hz i hp] at ht
  obtain ⟨w,hw,ht'⟩ := two_large _ _ eb ev (deg_sum _ _ ep) z
    (by split at ht <;> omega)
  have he : child (child p i z) i w = child p i w := by
    apply shares.fixed
    intro j _
    by_cases a : i=j
    · subst j; simp [child_axis]
    · simp only [child,axis_put_other _ _ _ _ a]
  refine ⟨w,by simpa only [child_axis,ne_eq,Option.some.injEq] using hw,?_⟩
  simp only [he,storm,countAt,child_edges L p hz i hp,ht',ite_true]

/-- Number of heavy points of a given parallel section. -/
def mass (L : List (Box d)) (J : List (Fin d)) (c : Window d) (i : Fin d) (z : Fin 3) :=
  room (J.erase i) (storm L) (child c i z)

theorem mass_sum (hj : J.Nodup) {i : Fin d} (hi : i∈J) (L : List (Box d)) (c : Window d) :
    sum3 (mass L J c i) = room J (storm L) c :=
  section_sum hj hi _ _

theorem through (hj : J.Nodup) {i : Fin d} (hi : i∈J) (c : Window d) (x : Row) :
    stamp (J.erase i) (child c i (x i.val)) x = stamp J c x := by
  have he : FiberPair.put x i.val (x i.val) = x := by
    funext j; unfold FiberPair.put; split
    · subst j; rfl
    · rfl
  rw [←section_stamp hj hi,he]

theorem mass_contains (hj : J.Nodup) {i : Fin d} (_hi : i∈J)
    (L : List (Box d)) (c : Window d) (x : Row) (z : Fin 3) :
    storm L (stamp (J.erase i) (child c i z) x) ≤ mass L J c i z :=
  row_member _ (simple_names (hj.erase _)) (fun y => storm L (stamp (J.erase i) (child c i z) y))
    (fun a b he => congrArg _ (stamp_eq _ _ a b he)) x

end Ternary.Zosterops
