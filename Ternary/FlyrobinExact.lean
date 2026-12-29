import Ternary.FlyrobinSpare

/-! Pool all duplicate savings before charging the selected mass-four tails. -/
namespace Ternary.Flyrobin
open Lower Chart
set_option maxHeartbeats 5210000
set_option maxRecDepth 5216

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch Crimsonchat Hawkeagle Graywing Quelea Whiteface Forestfinch
variable {v w : Fin 3}
open Antbird
open Dovesong
open Verdin
open Fourspot

theorem exact_charge {x y t : Int}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h₀ : x ≤ 2) (h₁ : y ≤ 2)
    (ht : 1 ≤ t) (he : 2 * x + y = t) :
    pos x + pos y = reserve t + tariff t y := by
  unfold pos reserve tariff
  split <;> split <;> split <;> split <;> omega

theorem ledger (h : Covers L) (i : Fin d) (x y : Tail i → Int)
    (hb : ∀ c, 2 * x c + y c = spans L i c)
    (hx : Light (rows L i) x) (hy : Light (rows L i) y)
    (he : Exact (rows L i) y) :
    total (rows L i) (fun c => pos (x c) + pos (y c)) + spare L i =
      L.length + bill L i y := by
  have g (c) (hc : c ∈ rows L i) :
      pos (x c) + pos (y c) = reserve (spans L i c) + tariff (spans L i c) (y c) :=
    exact_charge (hx c hc) (hy c hc) (cap (split_signal h i x y hb he) hx c hc)
      (cap he hy c hc) (mass_pos hc) (hb c)
  have hr := held L i
  have u : total (rows L i) (fun c => pos (x c) + pos (y c)) =
      total (rows L i) (fun c => reserve (spans L i c) + tariff (spans L i c) (y c)) := by
    apply Nat.le_antisymm
    · exact total_le _ _ _ fun c hc => Nat.le_of_eq (g c hc)
    exact total_le _ _ _ fun c hc => Nat.le_of_eq (g c hc).symm
  unfold bill
  rw [u,total_plus]
  omega

theorem pooled_bound (h : Covers L) (hf : Below d) (i : Fin d) (x y : Tail i → Int)
    (hb : ∀ c, 2 * x c + y c = spans L i c)
    (hx : Light (rows L i) x) (hy : Light (rows L i) y)
    (he : Exact (rows L i) y) :
    2^d + spare L i ≤ L.length + bill L i y := by
  rw [← ledger h i x y hb hx hy he]
  exact Nat.add_le_add_right (double_floor h hf i x y hb hx hy he) _

end Ternary.Flyrobin
