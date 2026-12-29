import Ternary.VerdinRate

/-! One integral test suffices, with parity and one exceptional local charge. -/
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

theorem two_for_one (h : Covers L) (hf : Below d) (i : Fin d)
    (x y : Tail i → Int) (hb : ∀ c, 2 * x c + y c = spans L i c)
    (hx : Light (rows L i) x) (hy : Light (rows L i) y)
    (he : Exact (rows L i) y)
    (hs : ∀ c ∈ rows L i, copiesAt L i c = 1 → spans L i c = 4 → y c ≠ 2) :
    2^d ≤ L.length := by
  have ht := double_floor h hf i x y hb hx hy he
  refine Nat.le_trans ht ?_
  rw [← counted L i]
  exact total_le _ _ _ (fun c hc => pay_tail hc (hb c) (hs c hc))

def Safe (L : List (Item d)) (i : Fin d) (y : Tail i → Int) :=
  (∀ c, (spans L i c - y c) % 2 = 0) ∧
  ∀ c ∈ rows L i, 0 ≤ y c ∧ y c ≤ spans L i c ∧
    (copiesAt L i c = 1 → spans L i c = 4 → y c ≠ 2)

theorem one_test (h : Covers L) (hf : Below d) (i : Fin d) (y : Tail i → Int)
    (hb : Safe L i y) (he : Exact (rows L i) y) :
    2^d ≤ L.length := by
  let x := fun c => (spans L i c - y c) / 2
  apply two_for_one h hf i x y _ _ (fun c hc => (hb.2 c hc).1) he
    (fun c hc => (hb.2 c hc).2.2)
  · intro c
    have := hb.1 c
    unfold x
    omega
  intro c hc
  have := (hb.2 c hc).2.1
  unfold x
  omega

end Ternary.Verdin
