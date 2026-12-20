import Ternary.StreamTable

/-! Exact compensation by three disjoint unions of islands. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Lower Chart SupportCode
open scoped Classical

private theorem restrict (v : Fin 3) (f : Window 6 → Nat) :
    subtotal (donor v) f = census 1 1 (fun x : Window 5 => region (none,x) * f (some v,x)) := by
  rw [subtotal,census]
  apply congrArg (census 1 1)
  funext x
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> simp [donor]

private theorem shift_price (f g : Window 5 → Nat)
    (a : census 1 1 (fun x => region (none,x) * f x) = 384)
    (b : census 1 1 (fun x => region (none,x) * g x) = 120) :
    census 1 1 (fun x => region (none,x) * (f x + 2*g x)) = 624 := by
  have row (x) : region (none,x) * (f x + 2*g x) =
      region (none,x) * f x + 2 * (region (none,x) * g x) := by
    rw [Nat.mul_add,Nat.mul_left_comm _ 2]
  rw [funext row,census_add,census_mul,a,b]

theorem donor_price (v : Fin 3) :
    census 1 1 (donor v) = 408 ∧ subtotal (donor v) (count realCover) = 624 := by
  constructor
  · have t := restrict v (fun _ => 1)
    simp only [subtotal,Nat.mul_one] at t
    rw [t]; exact mainCounts.1
  rw [restrict]
  simp only [realCover,letter_mass]
  apply shift_price _ _ _ blank_marks
  have a := partMass mainPart
  rw [mainCounts.2] at a
  exact a

theorem replacement (v : Fin 3) :
    subtotal (donor v) (count realCover) = census 1 1 (donor v) +
      9 * (census 1 1 region - subtotal region (count realCover)) := by
  rw [(donor_price v).2,(donor_price v).1,region_cost.1,region_cost.2.1]

theorem all_three :
    sumI (fun v : Fin 3 => subtotal (donor v) (count realCover) - census 1 1 (donor v)) =
      27 * (census 1 1 region - subtotal region (count realCover)) := by
  have h (v : Fin 3) : subtotal (donor v) (count realCover) - census 1 1 (donor v) = 216 := by
    rw [(donor_price v).2,(donor_price v).1]
  rw [funext h,region_cost.1,region_cost.2.1]; rfl

end Ternary.Active.Refine.Foot.Mixed
