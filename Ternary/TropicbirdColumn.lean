import Ternary.TropicbirdShadow

/-! Capacity from the actual non-root corner. -/
namespace Ternary.Tropicbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

theorem column (q : Twice L) (r : Point d) (c : Box d) :
    weighted L (fun b => edge r b c) ≤ 2 * 2^(bridges r c) := by
  by_cases e : matchesAt r c = 1
  · have z := wle (shadow_one e) L
    rw [wscale,count q,shadow_size,e] at z
    simp only [edge,ite_eq_left e]
    omega
  · simp [edge,e,wz]

/-- Choose the parent binary cube without deleting any position. -/
def corner : {d : Nat} → Point d → Box d
  | 0,_ => ()
  | _+1,r => (.omitOne r.1,corner r.2)

theorem corner_shape (r : Point d) :
    matchesAt r (corner r) = 0 ∧ bridges r (corner r) = d := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨e,v⟩ := ih r.2
    unfold matchesAt at *
    simp [Root.agreement,corner,bridges,e,v]

def volume (r : Point d) (b : Box d) :=
  if matchesAt r b = 0 then 2^(bridges r b) else 0

theorem corner_hit (r : Point d) (c : Box d) :
    layer r (corner r) c 0 = volume r c := by
  unfold volume
  by_cases h : matchesAt r c = 0
  · rw [ite_eq_left h,← mass_self h]
    unfold layer
    induction d with
    | zero => rfl
    | succ d ih =>
      have p (x : Fin 3) (s : Side) :
          co (localBand x (.omitOne x)) s = co (localBand x s) s := by
        cases s <;> rename_i y <;> revert y x <;> decide
      simp only [band,run,corner,p,ih _ _ (rest_reg h).2]
  · rw [ite_eq_right h]
    exact (absent _ _ _).1 (Nat.pos_of_ne_zero h)

theorem binary_total (q : Twice L) (r : Point d) :
    weighted L (volume r) = 2*2^d := by
  obtain ⟨h,e⟩ := corner_shape r
  have z := (ledger q h).1
  simpa only [corner_hit,e] using z

end Ternary.Tropicbird
