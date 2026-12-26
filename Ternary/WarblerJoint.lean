import Ternary.WarblerAxis

/-! A common weighted first-order ledger with one reserved occurrence. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

def held (L : List (Item d)) (r : Point d) (b : Box d) (i : Nat) :=
  Tropicbird.weighted L fun c => if lifts r b c i then layer r b c 0 else 0

theorem axis_exact (t : Twice L) (h : matchesAt r b = 0) {i : Nat} (hi : i ∈ axes r b) :
    held L r b i + flow L r b i = 2^(bridges r b) := by
  have e := (totals t h (single i)).2.1
  simp only [axis_split,wplus,one_count hi,Nat.one_mul] at e
  exact e

theorem wtotal (A : List α) (L : List (Item d)) (f : α → Box d → Nat) :
    total A (fun i => Tropicbird.weighted L (f i)) =
      Tropicbird.weighted L (fun b => total A fun i => f i b) := by
  induction A with
  | nil => simp [wz]
  | cons i A ih => simp only [total_cons,ih,wplus]

theorem score_exact (L : List (Item d)) (w : Nat → Nat) (r : Point d) (b : Box d) :
    Tropicbird.weighted L (fun c => score w r b c * layer r b c 0) =
      total (axes r b) (fun i => w i * held L r b i) := by
  have step (i : Nat) :
      w i * held L r b i = Tropicbird.weighted L
        (fun c => (if lifts r b c i then w i else 0) * layer r b c 0) := by
    unfold held
    rw [← wscale]
    apply congrArg (Tropicbird.weighted L)
    funext c
    split <;> simp
  simp only [step]
  rw [wtotal]
  simp only [sum_rhs,score]

theorem joint (t : Twice L) (h : matchesAt r b = 0) (w : Nat → Nat) :
    Tropicbird.weighted L (fun c => score w r b c * layer r b c 0) +
      payout L r b w = total (axes r b) w * 2^(bridges r b) := by
  rw [score_exact,payout,← total_plus,← sum_rhs]
  apply equal_sum
  intro i hi
  rw [← Nat.mul_add,axis_exact t h hi]

/-- Remove exactly one occurrence, even if another has the same value. -/
theorem deduct (ha : a ∈ L) (u : units a = 1) :
    ∃ R : List (Item d), ∀ f, Tropicbird.weighted L f =
      f a.1 + Tropicbird.weighted R f := by
  induction L with
  | nil => contradiction
  | cons e L ih =>
    rcases List.mem_cons.mp ha with z|z
    · subst e
      exact ⟨L,fun f => by rw [wcons,u,Nat.one_mul]⟩
    · obtain ⟨R,v⟩ := ih z
      exact ⟨e::R,fun f => by rw [wcons,wcons,v f]; omega⟩

end Ternary.Warbler
