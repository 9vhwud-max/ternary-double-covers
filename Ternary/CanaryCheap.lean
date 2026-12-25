import Ternary.CanaryPrice

/-! Upper bounds on the simultaneous supply of minimum letters. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest)
open Spruce (Rib)
variable {p q x y z : Seat}
def cheap (p q : Seat) :=
  let n := 162-paid p q
  decide (16*n≤8*fund0 p q) &&
  decide (6*n≤8*fund1 p q) &&
  decide (2*n≤8*fund2 p q) &&
  decide (2*n≤8*fund3 p q) &&
  decide (5*n≤8*fund4 p q)

theorem Passage.cheap_ok (h : Passage p q) : cheap p q=true := by
  obtain ⟨x,y,z,m,a,b,c⟩ := h
  have w := m.total
  simp only [cheap,paid,Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · apply decide_eq_true
    have := enough0 m
    have := real0 a; have := real0 b; have := real0 c; omega
  · apply decide_eq_true
    have := enough1 m
    have := real1 a; have := real1 b; have := real1 c; omega
  · apply decide_eq_true
    have := enough2 m
    have := real2 a; have := real2 b; have := real2 c; omega
  · apply decide_eq_true
    have := enough3 m
    have := real3 a; have := real3 b; have := real3 c; omega
  · apply decide_eq_true
    have := enough4 m
    have := real4 a; have := real4 b; have := real4 c; omega

end Ternary.Canary
