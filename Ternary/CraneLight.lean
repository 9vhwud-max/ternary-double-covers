import Ternary.SandhillSeven

/-! Two light planes must leave a positive price on each common line. -/
namespace Ternary.Crane
open Lower Chart
set_option maxHeartbeats 2990000
set_option maxRecDepth 4096

open Poliolimnas Greylag Leafbird Rosella
def glow (q : Plate) := tri fun i => line (interior q i)
def boundary (q : Plate) := useCount (turn q none)
structure Light (q : Plate) : Prop where
  ok : Leafbird.Rules q
  small : rate q≤2

variable {q t : Plate}

theorem reverse_light (h : Light q) : Light (turn q) :=
  ⟨flip h.ok,by rw [rate_turn];exact h.small⟩

theorem glow_lower (q : Plate) : 3*glow q≤hot (interior q) := by
  have t := sq_le (f:=fun i _ => line (interior q i))
    (g:=fun i j => high (interior q i j)) (fun i j => under (interior q i) j)
  simp only [glow,hot,sq,tri] at *
  omega

theorem limit (h : Light q) :
    3*glow q+boundary q+half (q none)≤4 := by
  have a := budget h.ok
  have b := glow_lower q
  have := h.small
  unfold boundary;omega

def Cross (q t : Plate) :=
  ∀ i, q (some i) none=0 →
    (∀ j, 2≤interior q i j) ∨ (∀ j, 2≤interior t i j)

theorem rising (r : Cross q t) : 3≤boundary q+glow q+glow t := by
  have y (i : Ltr) : 1≤lit (q (some i) none)+line (interior q i)+line (interior t i) := by
    by_cases z : q (some i) none=0
    · rcases r i z with w|w <;> rw [marked _ w] <;> omega
    simp only [lit,ite_eq_right z];omega
  have s := le3 y
  simp only [add3] at s
  exact s

theorem touched (a : Light q) (b : Light t) (r : Cross q t) :
    0<boundary q := by
  have := rising r;have := limit a;have := limit b
  omega

theorem along (h : Light q) :
    boundary (turn q)≤2*half (q none) := by
  have z := split_row _ (h.ok.horizontal none)
  have y := le3 (fun i => lit_le (q none (some i)))
  rw [boundary,turn_back]
  unfold useCount;omega

theorem dark (h : Light q) (u : 0<boundary q) (v : 0<boundary (turn q)) :
    glow q=0 := by
  have := along h;have := limit h
  omega

end Ternary.Crane
