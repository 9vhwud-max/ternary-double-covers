import Ternary.DrakeMix

/-! Move the binomial kernel through all windows and through each marked box. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
variable (P Q : Nat)
private theorem mixLayers (F : Nat → Nat) (d t : Nat) :
    census P Q (d := d) (fun c => F (stars c + t)) = mix P (3*Q) d F t := by
  induction d generalizing t with
  | zero => simp [census, stars, mix]
  | succ n ih =>
    simp only [census, stars, Option.some_ne_none, ite_true, ite_false,
      Nat.add_assoc, Nat.add_comm 1 t, census_add, ih, census_mul,mix]
    grind

theorem mixLayer_total (F : Nat → Nat) (d : Nat) :
    census P Q (d := d) (fun c => F (stars c)) = mix P (3*Q) d F 0 :=
  mixLayers P Q F d 0

private def unitWeight (n a : Nat) := if n = 1 then a else 0

private theorem unit_axis_one (v : Fin 3) (n a e : Nat) :
    P*unitWeight (overlap none (.one v) * n) e +
      Q*(unitWeight (overlap (some 0) (.one v) * n) a +
       unitWeight (overlap (some 1) (.one v) * n) a +
       unitWeight (overlap (some 2) (.one v) * n) a) =
    P*unitWeight n e + Q*unitWeight n a := by
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl|rfl|rfl <;> simp [overlap, Side.hit, unitWeight]

private theorem unit_axis_pair (v : Fin 3) (n a e : Nat) :
    P*unitWeight (overlap none (.omitOne v) * n) e +
      Q*(unitWeight (overlap (some 0) (.omitOne v) * n) a +
       unitWeight (overlap (some 1) (.omitOne v) * n) a +
       unitWeight (overlap (some 2) (.omitOne v) * n) a) =
    (2*Q)*unitWeight n a := by
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  have h₂ : n + n ≠ 1 := by omega
  rcases h with rfl|rfl|rfl <;> simp [overlap, Side.hit, unitWeight, h₂, Nat.two_mul] <;> grind

private theorem mixLayer_box (b : Box d) (F : Nat → Nat) (t : Nat) :
    census P Q (fun c => unitWeight (vol c b) (F (stars c + t))) =
    (2*Q) ^ pairs b * mix P Q (d - pairs b) F t := by
  induction d generalizing t with
  | zero => simp [unitWeight, census, stars, vol, mix, pairs]
  | succ n ih =>
    have hk := pairs_le b.2
    cases hb : b.1 with
    | one v =>
      simp only [census, stars, vol, hb, Option.some_ne_none, ite_true, ite_false,
        Nat.add_assoc (stars _), Nat.add_comm 1 t, unit_axis_one,
        census_add, census_mul, ih, pairs, show n + 1 - pairs b.2 = n - pairs b.2 + 1 by omega,
        mix]
      grind
    | omitOne v =>
      simp only [census, stars, vol, hb, Option.some_ne_none, ite_true, ite_false,
        unit_axis_pair, census_mul, ih, pairs,
        Nat.succ_sub_succ_eq_sub, Nat.pow_succ]
      ac_rfl

theorem mixLayer_units (L : List (Box d)) (K : Nat → Nat → Nat) :
    census P Q (fun c => total (units L c) (fun b => K (pairs b) (stars c))) =
      total L (fun b => (2*Q) ^ pairs b * mix P Q (d - pairs b) (K (pairs b)) 0) := by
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
  exact mixLayer_box P Q b (K (pairs b)) 0

end Ternary.Drake
