import Ternary.JackdawLevel

/-! A varying axis pays an additional unit under a one-axis exemption. -/
namespace Ternary.Jackdaw
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

variable {i : Fin (d+1)}

theorem stopped (ih : Stage d) (p : FlareCut.Balanced L) (s : Series L)
    (t : Stop L i) (h : Spare L U i) : Weak L U i := by
  have v (j) := ih.plain _ _ (LimeProfile.fixed p i j)
    (descend_series (child_fixed L i j) s) 1 (by decide) (fixed_spare h j)
  have z := ih.plain _ _ (LimeFree.evenSingles p i)
    (descend_series (child_free L i) s) 1 (by decide)
    (Hoopoe.single p (some_spare h) (fun j => t _))
  have q := ledger i v z
  have := reach_base L i
  constructor
  · unfold Enough;omega
  intro b
  have := many b
  omega

theorem stop_short {j : Fin d} (r : Stop A j) : Short A j :=
  ⟨fun k _ t _ => (r k t).elim,fun k t => (r k t).elim⟩

theorem brief (ih : Stage d) (p : FlareCut.Balanced L) (s : Series L)
    (t : Short L i) (h : Spare L U i) : Enough L U 2 := by
  have v (j) := ih.plain _ _ (LimeProfile.fixed p i j)
    (descend_series (child_fixed L i j) s) 1 (by decide) (fixed_spare h j)
  have f := child_free L i
  have b := LimeFree.evenSingles p i
  have u := descend_series f s
  have e : Enough (singles L i) (singles U i) 2 := by
    by_cases g : ∃ j, Joint L i (old i j)
    · obtain ⟨j,a⟩ := g
      exact (ih.stop _ _ b u j (stop_child f (t.2 _ a))
        (double_spare p (some_spare h) t.1 a)).1
    have z := ih.plain _ _ b u 1 (by decide)
      (Hoopoe.single p (some_spare h) (fun j a => g ⟨j,a⟩))
    unfold Enough at *
    omega
  apply settle i v e
  have := reach_base L i;omega

end Ternary.Jackdaw
