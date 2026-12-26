import Ternary.VeerySubset

/-! No two directions can both have low contact mass. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

def flow (L : List (Item d)) (r : Point d) (b : Box d) (i : Nat) :=
  receipt L r b (single i)

theorem split_receipt (L : List (Item d)) (r : Point d) (b : Box d)
    {i j : Nat} (ne : i ≠ j) :
    receipt L r b (two i j) = flow L r b i + flow L r b j := by
  have z (c : Box d) : piece (two i j) r b c =
      piece (single i) r b c + piece (single j) r b c := by
    simp only [piece,single,two,decide_eq_true_eq]
    split <;> split <;> split <;> omega
  unfold flow receipt
  rw [funext z,wplus]

theorem ordinary_pair (q : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0)
    {i j : Nat} (hi : i ∈ axes r a.1) (hj : j ∈ axes r a.1) (ne : i ≠ j) :
    2 * 2^(bridges r a.1) ≤
      4 * flow L r a.1 i + 4 * flow L r a.1 j := by
  have v := subset q ha h (two i j) 1
  dsimp only at v
  rw [two_count hi hj ne,split_receipt L r a.1 ne] at v
  rcases units_range a with p|p <;> rw [p] at v <;> omega

theorem mask_axis (q : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0)
    (p : units a = 2) {i : Nat} (hi : i ∈ axes r a.1) :
    2^(bridges r a.1) ≤ flow L r a.1 i := by
  have v := subset q ha h (single i) 1
  dsimp only at v
  rw [one_count hi,p] at v
  unfold flow
  omega

end Ternary.Veery
