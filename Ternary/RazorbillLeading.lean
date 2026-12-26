import Ternary.RazorbillMissing

/-! Removing lower-order terms in a full product. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

theorem peel_step (a b x y : Bool) :
    Bool.xor (a && (x && b)) (a && (y && b)) =
      ((a && Bool.xor x y) && b) := by
  revert a b x y; decide

/-- Lower-degree tails can all be removed even when factors share variables. -/
theorem Base.peel (D : Base α) (F H : β → Pairing α → Bool)
    (L : ∀ i, Low 2 (F i)) (Q : ∀ i, Low 2 (H i))
    (diff : ∀ i, Low 1 (fun w => Bool.xor (F i w) (H i w)))
    (I : List β) {U : Pairing α → Bool} (q : Low r U)
    (size : r + 2*I.length ≤ 2*D.axes.length) :
    D.sigma (fun w => U w && every I (fun i => F i w)) =
    D.sigma (fun w => U w && every I (fun i => H i w)) := by
  induction I generalizing U r with
  | nil => rfl
  | cons i I ih =>
    have sm : r + 1 + 2*I.length < 2*D.axes.length := by
      rw [List.length_cons] at size; omega
    have e := D.cancel ((q.mul (diff i)).mul (every_low I F L)) sm
    simp only [← peel_step] at e
    rw [D.plus] at e
    have step (x y : Bool) (k : Bool.xor x y = false) : x = y := by
      cases x <;> cases y <;> simp_all
    simp only [every]
    apply (step _ _ e).trans
    have t := ih (q.mul (Q i)) (by omega)
    simp only [Bool.and_assoc] at t
    exact t

theorem Base.leading (D : Base α) (F H : α → Pairing α → Bool)
    (L : ∀ i, Low 2 (F i)) (Q : ∀ i, Low 2 (H i))
    (diff : ∀ i, Low 1 (fun w => Bool.xor (F i w) (H i w))) :
    D.sigma (fun w => every D.axes (fun i => F i w)) =
    D.sigma (fun w => every D.axes (fun i => H i w)) := by
  simpa using D.peel F H L Q diff D.axes (const_low (n := 0) true) (by omega)

theorem every_congr (A : List α) {f g : α → Bool} (e : ∀ i ∈ A, f i = g i) :
    every A f = every A g := by
  apply Bool.eq_iff_iff.mpr
  rw [every_iff,every_iff]
  exact ⟨fun h i hi => (e i hi).symm.trans (h i hi), fun h i hi => (e i hi).trans (h i hi)⟩

theorem parity_single {A : List α} {a : α} (nd : A.Nodup)
    (ha : a ∈ A) (f : α → Bool) (h : ∀ x, f x = true ↔ x = a) :
    parity A f = true := by
  induction A with
  | nil => simp at ha
  | cons x A ih =>
    rw [List.nodup_cons] at nd
    rw [parity]
    rcases List.mem_cons.mp ha with e|m
    · subst x
      have q : parity A f = false := by
        apply parity_off
        intro y hy
        cases b : f y with
        | false => rfl
        | true =>
          have eq := (h y).mp b
          exact False.elim (nd.1 (eq ▸ hy))
      rw [q,(h a).mpr rfl]
      rfl
    · have x0 : f x = false := by
        cases b : f x with
        | false => rfl
        | true =>
          have eq := (h x).mp b
          exact False.elim (nd.1 (eq.symm ▸ m))
      rw [x0,ih nd.2 m]
      rfl

end Ternary.Razorbill
