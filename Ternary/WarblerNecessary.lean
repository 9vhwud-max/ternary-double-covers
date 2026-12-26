import Ternary.WarblerBudget

/-! Simultaneous obstructions at every root. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- All three fee tests must fail on one row at every root. -/
theorem failures {B : List (Box d)} (t : Double B) (v : B.length ≤ 2^d)
    (r : Point d) :
    ∃ b ∈ B, matchesAt r b = 0 ∧ ¬ Qualified (tag B []) r (b,false) := by
  by_cases e : ∃ b ∈ B, matchesAt r b = 0 ∧ ¬ Qualified (tag B []) r (b,false)
  · exact e
  have x : Fits (tag B []) r := by
    intro a ha g
    simp [tag] at ha
    obtain ⟨b,hb,rfl⟩ := ha
    by_cases y : Qualified (tag B []) r (b,false)
    · exact y
    · exact False.elim (e ⟨b,hb,g,y⟩)
  exact False.elim (Nat.not_le_of_lt (ordinary_strict t x) v)

theorem strong_fee {B : List (Box d)} (t : Double B) (v : B.length ≤ 2^d)
    (r : Point d) :
    ∃ b ∈ B, matchesAt r b = 0 ∧ Heavy (tag B []) r (b,false) ∧
      ∀ z, z ≤ bridges r b →
        7*bridges r b ≤ 5*((bridges r b-z)*(bridges r b-z)) →
        let m := 2^(bridges r b)
        let F := total (axes r b) (peak (tag B []) r b)
        z*z*m+4*F < 2*m*F := by
  obtain ⟨b,hb,g,n⟩ := failures t v r
  have w : ¬ Paid (tag B []) r (b,false) := fun h => n (.inl h)
  refine ⟨b,hb,g,⟨w,fun _ e => ⟨spread w e,fun _ p => concentration w e p⟩⟩,?_⟩
  intro z lo gap
  exact Nat.lt_of_not_ge (fun e => n (.inr ⟨rfl,.inl ⟨z,lo,gap,e⟩⟩))

end Ternary.Warbler
