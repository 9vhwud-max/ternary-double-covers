import Ternary.VeeryRates

/-! An explicit schedule of contact-dependent rates. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

variable {w : Nat → Nat}

/-- The largest usable integer rate at one donor. The value for a donor
without contact on this axis will instead be the full rate. -/
def limit (r : Point d) (b : Box d) (e : Item d) (i : Nat) : Nat :=
  if edge r b e.1 ≠ 0 ∧ slot r e.1 = i then 2^(d-bridges r e.1) / units e else 2^d

def quote (L : List (Item d)) (r : Point d) (b : Box d) (i : Nat) : Nat :=
  L.foldr (fun e n => min (limit r b e i) n) (2^d)

theorem quote_cap (L : List (Item d)) (r : Point d) (b : Box d) (i : Nat) :
    quote L r b i ≤ 2^d := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih => exact Nat.le_trans (Nat.min_le_right _ _) ih

theorem quote_donor (he : e ∈ L) (r : Point d) (b : Box d) (i : Nat) :
    quote L r b i ≤ limit r b e i := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    rcases List.mem_cons.mp he with u|u
    · subst a; exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih u)

theorem quote_rates (L : List (Item d)) (r : Point d) (b : Box d) :
    Rates L r b (quote L r b) := by
  intro e he p
  have v := quote_donor he r b (slot r e.1)
  rw [limit,ite_eq_left ⟨p,rfl⟩] at v
  have z := units_range e
  exact (Nat.le_div_iff_mul_le (by omega : 0 < units e)).mp v

theorem quote_optimal (h : Rates L r b w) (i : Nat) (hw : w i ≤ 2^d) :
    w i ≤ quote L r b i := by
  induction L with
  | nil => exact hw
  | cons a L ih =>
    refine Nat.le_min.mpr ⟨?_,?_⟩
    · unfold limit
      split
      · rename_i v
        have z := units_range a
        apply (Nat.le_div_iff_mul_le (by omega : 0 < units a)).mpr
        rw [← v.2]; exact h a List.mem_cons_self v.1
      · exact hw
    · exact ih (fun e he => h e (List.mem_cons_of_mem _ he))

def market (L : List (Item d)) (r : Point d) (b : Box d) :=
  total (axes r b) (quote L r b)

end Ternary.Veery
