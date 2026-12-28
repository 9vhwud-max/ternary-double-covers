import Ternary.LeafbirdBalance

/-! Add both readings of the six boundary lines in one panel. -/
namespace Ternary.Stonechat
open Lower Chart
set_option maxHeartbeats 2950000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
open Koel
open Leafbird
abbrev Band := Ltr → Plate
abbrev Rays := Ltr → Strip
def scan (q : Plate) : Rays := fun i => q (some i)
def support (q : Plate) : Mat := fun i j => lit (interior q i j)
def pay (x : Rays) := tri fun i => cash (x i)
def due (f : Nat) (x : Rays) := tri fun i => debit f (x i)
def bill (o k : Nat) (a : Band) := tri fun i => stub o k (a i)
def sumRate (a : Band) := tri fun i => rate (a i)

theorem scan_due (f : Nat) (q : Plate) :
    due f (scan q)+due f (scan (turn q))=both f (support q) := rfl

theorem row_cash {x : Strip} (h : Greylag.four x%2=0) :
    cash x=300*(Greylag.four x+x none) := by
  unfold cash half;omega

theorem pay_open {q : Plate} (h : Rules q) :
    pay (scan q)=300*tri (fun i => Greylag.four (q (some i))+q (some i) none) := by
  unfold pay scan
  simp only [fun i => row_cash (h.horizontal i),mul3]

theorem pay_both {q : Plate} (h : Rules q) :
    pay (scan q)+pay (scan (turn q))+600*q none none=2400*rate q := by
  rw [pay_open h,pay_open (flip h)]
  have a := h.exact_rate
  simp only [Leafbird.mass,tri,Greylag.four,turn] at *
  omega

theorem one_rate {q : Plate} (h : Rules q) {i j} (t : 0<q i j) : 1≤rate q := by
  have a := h.exact_rate
  simp only [Leafbird.mass,Greylag.four] at a
  rcases Rosella.choices i with rfl|rfl|rfl|rfl <;>
    rcases Rosella.choices j with rfl|rfl|rfl|rfl <;> omega

end Ternary.Stonechat
