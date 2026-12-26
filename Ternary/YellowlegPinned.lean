import Ternary.YellowlegLoads

/-! The whole contact profile is independent of the completion. -/
namespace Ternary.Yellowleg
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery Warbler Lapwing
variable {d : Nat} {α β : Type}

def paidAt (B : List (Box d)) (w : Nat → Nat) :=
  payout (tag B []) (home d) (face d) w

theorem zero_product {A : List α} {f : α → Nat} (e : total A f = 0)
    (g : α → Nat) : total A (fun x => g x * f x) = 0 := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [total_cons] at e ⊢
    rw [show f a = 0 by omega,Nat.mul_zero,Nat.zero_add]
    exact ih (by omega)

/-- The completion may be arbitrary. It has no room left on the
binary corner, so the weighted first receipts are already pinned. -/
theorem pinned {H : Fan d} {R : List (Box d)}
    (t : Double (deck H ++ R)) (w : Nat → Nat) :
    total (Lapwing.group d) (fun x => loadAt w (H x)) +
      paidAt (deck H ++ R) w = total (row d) w * 2^d := by
  have a := joint (ordinary _ t) (corner_reg d) w
  let g := score w (home d) (face d)
  change Tropicbird.weighted _ (fun c => g c * massAt d c) + _ = _ at a
  rw [split_deck,corner_size,zero_product (empty_rest t) g] at a
  simp only [g,self_score,Nat.zero_mul,Nat.zero_add,leaf_mass,leaf_load,
    Nat.mul_one,Nat.add_zero] at a
  exact a

theorem realized {H : Fan d} (v : Admits H) :
    ∃ B, Double B ∧ face d ∈ B ∧
      ∀ w, total (Lapwing.group d) (fun x => loadAt w (H x)) + paidAt B w =
        total (row d) w * 2^d := by
  refine ⟨_,finish H v,?_,pinned (finish H v)⟩
  simp [deck]

end Ternary.Yellowleg
