import Ternary.TropicbirdColumn

/-! First-layer inequality without a restriction on the cover. -/
namespace Ternary.Tropicbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- Pay for regular occurrences and keep the slack at both ends of the range. -/
def base (r : Point d) (a : Item d) := if matchesAt r a.1 = 0 then 1 else 0

def extra (r : Point d) (a : Item d) :=
  if matchesAt r a.1 = 0 then saving (bridges r a.1) (units a) else 0

def firstFee (r : Point d) (a : Item d) :=
  if matchesAt r a.1 = 1 then units a * 2^(bridges r a.1) else 0

def rowCost (L : List (Item d)) (r : Point d) (a : Item d) :=
  if matchesAt r a.1 = 0 then grant L r a.1 else 0

theorem row_bill (q : Twice L) (ha : a ∈ L) (r : Point d) :
    units a * volume r a.1 + extra r a ≤ 2 * base r a + rowCost L r a := by
  by_cases h : matchesAt r a.1 = 0
  · simp only [volume,base,rowCost,extra,ite_eq_left h,Nat.mul_one]
    exact (account q ha h).pay (units_range a)
  · simp [volume,base,rowCost,extra,h]

theorem donor (q : Twice L) (r : Point d) (a : Item d) :
    weighted L (fun b => units a * edge r b a.1) ≤ 2*firstFee r a := by
  by_cases h : matchesAt r a.1 = 1
  · rw [wscale,firstFee,ite_eq_left h,Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (column q _ _)
  · simp [edge,h,wz]

theorem expenses (q : Twice L) (r : Point d) :
    total L (rowCost L r) ≤ 2*total L (firstFee r) := by
  have h : total L (rowCost L r) ≤ weighted L (grant L r) := by
    apply total_le
    intro a ha
    rcases units_range a with e|e <;> simp only [rowCost,e] <;> split <;> omega
  have co : weighted L (grant L r) =
      total L (fun a => weighted L (fun b => units a * edge r b a.1)) := by
    simp only [weighted,grant,← total_scale]
    exact interchange _ _ (fun a c : Item d => units a * (units c * edge r a.1 c.1))
  rw [co] at h
  rw [← total_scale]
  exact Nat.le_trans h (total_le _ _ _ (fun a _ => donor q r a))

/-- The uncapped inequality, including arbitrary higher matching layers. -/
theorem first_boundary (q : Twice L) (r : Point d) :
    2*2^d + total L (extra r) ≤ 2*total L (base r) + 2*total L (firstFee r) := by
  have h := total_le L _ _ (fun a ha => row_bill q ha r)
  rw [total_plus,total_plus,total_scale] at h
  have u := binary_total q r
  unfold weighted at u
  rw [u] at h
  exact Nat.le_trans h (Nat.add_le_add_left (expenses q r) _)

end Ternary.Tropicbird
