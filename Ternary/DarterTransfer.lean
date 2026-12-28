import Ternary.DarterSections

/-! The surplus and the excess of depth share the same rounding allowance. -/
namespace Ternary.Darter
open Lower Chart
set_option maxHeartbeats 2480000
set_option maxRecDepth 4096

open Joint hiding row
open Wigeon Dunlin
open Hazel (sumCuts)
variable {d n m k : Nat} {L : List (Box (d+1))}

def Profile (d m n c g : Nat) : Prop :=
  ∀ L : List (Box (d+1)), Double L →
    n≤L.length ∧ (L.length=n → broken m L≤expensive m L ∧
      expensive m L≤surplus m L ∧ surplus m L≤g ∧ surplus m L+Dunlin.dep L=g+c)

theorem advance {c g : Nat} (lo : ∀ B : List (Box d), Double B → m≤B.length)
    (price : Depth (d+1) c)
    (lower : (2*(d+1)-2)*(n-1)<3*(d+1)*m+c)
    (eq : (2*(d+1)-2)*n=3*(d+1)*m+c+g) :
    Profile d m n c g := by
  intro L h
  obtain ⟨u,v,w⟩ := extras h lo
  have k := ticks price h
  constructor
  · by_cases a : n≤L.length
    · exact a
    have l := Nat.mul_le_mul_left (2*(d+1)-2) (show L.length≤n-1 by omega)
    omega
  intro q
  rw [← q] at eq
  omega

end Ternary.Darter
