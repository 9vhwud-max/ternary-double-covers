import Ternary.ForkPriceMain

/-! The old star island remains closed, though not necessarily connected,
when its leading star is replaced by any one fixed letter. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Lower Chart Cascade.Crossing.Test

theorem shift_closed (v : Fin 3) :
    ClosedOn realCover (fun w : Window 6 => if w.1 = some v then region (none,w.2) else 0) := by
  rintro ⟨u,x⟩ i a t
  cases i using Fin.cases with
  | zero =>
    have z : region (none,x) = 0 := by
      apply Classical.byContradiction; intro b
      have e : ∃ j, serves realCover j (none,x) := by
        have s : ∀ y, Walk realCover (w 0) y → ∃ j, serves realCover j y := by
          intro y h
          cases h with
          | here => exact ⟨_,region_island.direction⟩
          | step _ q r => exact ⟨_,keep q r⟩
        exact s _ (region_walk x b)
      obtain ⟨j,p⟩ := e
      have eq := (fixed_outside region_island.direction (region_walk x b)).2 j p
      have g : serves realCover 0 (none,x) := keep a none
      have r := g.1.2 j p.1.1
      rw [eq] at r
      exact Nat.not_le_of_lt (realStrict 0) r
    change (if t = some v then region (none,x) else 0) =
      (if u = some v then region (none,x) else 0)
    simp [z]
  | succ j =>
    have o : field realCover j.succ (none,x) % 2 = 1 :=
      (realField j x none u).trans a.1.1
    have p := tail_serves j x ((tail_odd j x).mp o)
    have b : region (none,put x j t) = region (none,x) := region_closed _ _ p t
    change (if u = some v then region (none,put x j t) else 0) =
      (if u = some v then region (none,x) else 0)
    rw [b]

end Ternary.Active.Refine.Foot.Mixed
