import Ternary.VeeryConvex

/-! Simultaneous quadratic bounds for all directions. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

def receipt (L : List (Item d)) (r : Point d) (b : Box d) (u : Pick) :=
  weighted L (piece u r b)

theorem aggregate (ha : a ∈ L) (h : matchesAt r a.1 = 0) (u : Pick) (t : Nat) :
    let z := fun j => weighted L fun c => stripHit u r a.1 c j
    2*t*z 1 + units a * (t*(t+1)*2^(bridges r a.1)) ≤
      2*z 2 + t*(t+1)*z 0 + 2*t*receipt L r a.1 u := by
  have w := distinguished ha (fun c => all_pick u r a.1 c t)
    (by rw [(diagonal u r a.1).1,Nat.mul_zero])
  have e : piece u r a.1 a.1 = 0 := by simp [piece,edge,h]
  have y := (at_zero u r a.1 a.1).trans (mass_self h)
  simp only [wplus,wscale,e,(diagonal u r a.1).2,y,Nat.mul_zero,
    Nat.add_zero,Nat.zero_add] at w
  exact w

/-- The quadratic test applies on every subset with the full volume. -/
theorem subset (q : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0) (u : Pick) (t : Nat) :
    let k := number (axes r a.1) u
    let m := 2^(bridges r a.1)
    4*t*k*m + 2*t*(t+1)*units a*m + k*m ≤
      k*k*m + 4*t*(t+1)*m + 4*t*receipt L r a.1 u := by
  obtain ⟨p,v,z⟩ := totals q h u
  have y := aggregate ha h u t
  dsimp only at y p v z ⊢
  rw [p,v] at y
  generalize number (axes r a.1) u = k at *
  generalize 2^(bridges r a.1) = m at *
  grind

end Ternary.Veery
