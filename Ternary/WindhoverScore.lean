import Ternary.WindhoverTest

/-! A missing canonical contribution needs an actual noncanonical hit. -/
namespace Ternary.Windhover
open Cycle Lift
set_option maxHeartbeats 6630000
set_option maxRecDepth 6636

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing
variable {d : Nat} {L : List Tile} {b : Tile} {x : Pt}

def score (d : Nat) (L : List Tile) (x : Pt) :=
  tri (fun i => freq d L i (x.count i))

theorem accounted (h : Exact d L) (s : Symmetric L) (w : x.length=d) :
    (L.map (tests x)).sum = score d L x ∧ sumAt L x=2 := by
  refine ⟨?_,h.2 _ w⟩
  rw [all_tests]
  simp only [score,frequency s w]

theorem score_le (t : 1 ≤ d) (h : Exact d L) (s : Symmetric L) (w : x.length=d) :
    score d L x ≤ 2 := by
  obtain ⟨u,v⟩ := accounted h s w
  rw [←u,←v]
  clear h s u v
  induction L with
  | nil => exact Nat.le_refl 0
  | cons b L ih =>
    rw [List.map_cons,List.sum_cons,at_cons]
    exact Nat.add_le_add (tests_le (w.symm ▸ t) b) ih

theorem shortage (h : Exact d L) (s : Symmetric L) (w : x.length=d)
    (r : score d L x < 2) : ∃ b ∈ L, inc b x=1 ∧ ¬Canonical b := by
  obtain ⟨u,v⟩ := accounted h s w
  rw [←u,←v] at r
  clear h s u v
  induction L with
  | nil => exact False.elim (Nat.lt_irrefl 0 r)
  | cons b L ih =>
    rw [List.map_cons,List.sum_cons,at_cons] at r
    by_cases a : tests x b < inc b x
    · exact ⟨b,by simp,actual a⟩
    obtain ⟨c,j,k⟩ := ih (by omega)
    exact ⟨c,List.mem_cons_of_mem _ j,k⟩

theorem saturated (t : 1 ≤ d) (h : Exact d L) (s : Symmetric L)
    (w : x.length=d) (u : ∀ b∈L, inc b x=1 → Canonical b) :
    score d L x = 2 := by
  have k := score_le t h s w
  by_cases a : score d L x < 2
  · obtain ⟨b,j,f,g⟩ := shortage h s w a
    exact (g (u b j f)).elim
  omega

end Ternary.Windhover
