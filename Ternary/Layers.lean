import Ternary.LayerDefs

/-!
# Counting by layers

The layer of a window is the number of its free coordinates. On a pair
side a unit trace allows either of two fixed letters. On a singleton side
the allowed choices are its letter and a star.
-/

namespace Ternary.Chart
open Lower

variable {d : Nat}

private theorem all_layers (F : Nat → Nat) (d t : Nat) :
    census 1 1 (d := d) (fun c => F (stars c + t)) = allWeight d F t := by
  induction d generalizing t with
  | zero => simp [census, stars, allWeight]
  | succ n ih =>
    simp only [census, stars, Option.some_ne_none, ite_true, ite_false,
      Nat.one_mul, Nat.add_assoc, Nat.add_comm 1 t, census_add, ih, allWeight]
    omega

theorem layer_total (F : Nat → Nat) (d : Nat) :
    census 1 1 (d := d) (fun c => F (stars c)) = allWeight d F 0 :=
  all_layers F d 0

private def unitWeight (n a : Nat) := if n = 1 then a else 0

private theorem unit_axis_one (v : Fin 3) (n a e : Nat) :
    unitWeight (overlap none (.one v) * n) e +
      (unitWeight (overlap (some 0) (.one v) * n) a +
       unitWeight (overlap (some 1) (.one v) * n) a +
       unitWeight (overlap (some 2) (.one v) * n) a) =
    unitWeight n e + unitWeight n a := by
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl|rfl|rfl <;> simp [overlap, Side.hit, unitWeight]

private theorem unit_axis_pair (v : Fin 3) (n a e : Nat) :
    unitWeight (overlap none (.omitOne v) * n) e +
      (unitWeight (overlap (some 0) (.omitOne v) * n) a +
       unitWeight (overlap (some 1) (.omitOne v) * n) a +
       unitWeight (overlap (some 2) (.omitOne v) * n) a) =
    2 * unitWeight n a := by
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  have h₂ : n + n ≠ 1 := by omega
  rcases h with rfl|rfl|rfl <;> simp [overlap, Side.hit, unitWeight, h₂, Nat.two_mul]

private theorem layer_box (b : Box d) (F : Nat → Nat) (t : Nat) :
    census 1 1 (fun c => unitWeight (vol c b) (F (stars c + t))) =
    2 ^ pairs b * costWeight (d - pairs b) F t := by
  induction d generalizing t with
  | zero => simp [unitWeight, census, stars, vol, costWeight, pairs]
  | succ n ih =>
    have hk := pairs_le b.2
    cases hb : b.1 with
    | one v =>
      simp only [census, stars, vol, hb, Option.some_ne_none, ite_true, ite_false,
        Nat.one_mul, Nat.add_assoc (stars _), Nat.add_comm 1 t, unit_axis_one,
        census_add, ih, pairs, show n + 1 - pairs b.2 = n - pairs b.2 + 1 by omega,
        costWeight, Nat.mul_add]
    | omitOne v =>
      simp only [census, stars, vol, hb, Option.some_ne_none, ite_true, ite_false,
        Nat.one_mul, unit_axis_pair, census_mul, ih, pairs,
        Nat.succ_sub_succ_eq_sub, Nat.pow_succ]
      ac_rfl

theorem layer_units (L : List (Box d)) (K : Nat → Nat → Nat) :
    census 1 1 (fun c => total (units L c) (fun b => K (pairs b) (stars c))) =
      total L (fun b => 2 ^ pairs b * costWeight (d - pairs b) (K (pairs b)) 0) := by
  have e (M : List (Box d)) (c : Window d) :
      total (units M c) (fun b => K (pairs b) (stars c)) =
      total M (fun b => unitWeight (vol c b) (K (pairs b) (stars c))) := by
    induction M with
    | nil => rfl
    | cons b bs ih =>
      by_cases h : vol c b = 1 <;>
        simp [units, h, unitWeight] at ih ⊢ <;> exact ih
  simp only [e, census_total]
  apply congrArg (total L)
  funext b
  exact layer_box b (K (pairs b)) 0

private def fullWindow : (n : Nat) → Window n
  | 0 => ()
  | n+1 => (none, fullWindow n)

/-- Volume identity counting multiplicity on both sides. -/
theorem volume {L : List (Box d)} (h : Double L) :
    total L (fun b => 2 ^ pairs b) = 2 * 3 ^ d := by
  have hv : vol (fullWindow d) = fun b => 2 ^ pairs b := by
    funext b
    clear h L
    induction d with
    | zero => rfl
    | succ n ih =>
      have ho : overlap none b.1 = isPair b.1 + 1 := by
        cases b.1 with
        | one x | omitOne x => revert x; decide
      rw [vol, fullWindow]
      change overlap none b.1 * vol (fullWindow n) b.2 = _
      rw [ho, ih]
      cases hb : b.1 <;> simp [isPair, pairs, hb, Nat.pow_succ, Nat.mul_comm]
  rw [← hv, ← mass_tally, show tally L = (fun _ => 2) from funext h]
  clear hv h L
  induction d with
  | zero => rfl
  | succ n ih => simp only [mass, fullWindow, ih, Nat.pow_succ]; omega

end Ternary.Chart
