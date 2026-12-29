import Ternary.DovesongOne

/-! Local accounting for a simultaneous pair of lower-dimensional mixed covers. -/
namespace Ternary.Verdin
open Lower Chart
set_option maxHeartbeats 5190000
set_option maxRecDepth 5196

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch Crimsonchat Hawkeagle Graywing Quelea Whiteface Forestfinch
variable {v w : Fin 3}
open Antbird
open Dovesong

theorem double_floor (h : Covers L) (hf : Below d) (i : Fin d)
    (x y : Tail i → Int) (hb : ∀ c, 2 * x c + y c = spans L i c)
    (hx : Light (rows L i) x) (hy : Light (rows L i) y)
    (he : Exact (rows L i) y) :
    2^d ≤ total (rows L i) (fun c => pos (x c) + pos (y c)) := by
  have hx' := split_signal h i x y hb he
  have hl := hf _ (dim i true).1
  have h₀ := Hawkeagle.floor hx' hx hl
  have h₁ := Hawkeagle.floor he hy hl
  have hd := (halves i true (plain d) (vacant d) (blank d)).2.2.1
  unfold support at *
  rw [total_plus]
  calc
    2^d = 2^(left (cut i true)) + 2^(left (cut i true)) := by
      exact (congrArg (fun z : Nat => 2^z) hd.symm).trans (by rw [Nat.pow_succ,Nat.mul_two])
    _ ≤ _ := Nat.add_le_add h₀ h₁

theorem pay_tail {c : Tail i} (hc : c ∈ rows L i) {x y : Int}
    (hb : 2 * x + y = spans L i c)
    (hs : copiesAt L i c = 1 → spans L i c = 4 → y ≠ 2) :
    pos x + pos y ≤ copiesAt L i c := by
  have hd := positive_count hc
  by_cases he : copiesAt L i c = 1
  · have ht := lone he
    have hu := hs he
    unfold pos
    split <;> split <;> omega
  unfold pos
  split <;> split <;> omega

end Ternary.Verdin
