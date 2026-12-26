import Ternary.VeeryLevel

/-! Every root needs a row violating all tests simultaneously. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

def Heavy (L : List (Item d)) (r : Point d) (a : Item d) :=
  let k := bridges r a.1
  let m := 2^k
  ¬ Paid L r a ∧ ∀ H, Covers L r a.1 H →
    let F := total (axes r a.1) H
    (if units a = 1 then k*k*m + 8*F < 4*m*F else k*k*m + F < m*F) ∧
    ∀ n, 0 < n →
    (List.filter (fun i => decide (H i ≤ n)) (axes r a.1)).length <
        (if units a = 1 then 4 else 1)*n

theorem necessity (x : ¬ Works L r) :
    ∃ a ∈ L, matchesAt r a.1 = 0 ∧ Heavy L r a := by
  by_cases z : ∃ a ∈ L, matchesAt r a.1 = 0 ∧ Heavy L r a
  · exact z
  apply False.elim
  apply x
  intro a ha h
  by_cases e : Paid L r a
  · exact e
  exact False.elim (z ⟨a,ha,h,e,fun _ v =>
    ⟨spread e v,fun _ p => concentration e v p⟩⟩)

theorem mixed_obstruction (q : Twice L) (v : L.length < 2^d) (r : Point d) :
    ∃ a ∈ L, matchesAt r a.1 = 0 ∧ Heavy L r a := by
  apply necessity
  intro z
  have y := market_bound q z
  omega

theorem obstruction {B : List (Box d)} (q : Double B) (v : B.length ≤ 2^d)
    (r : Point d) :
    ∃ b ∈ B, matchesAt r b = 0 ∧ Heavy (tag B []) r (b,false) := by
  have e : ¬ Works (tag B []) r := fun t => Nat.not_le_of_lt (original q t) v
  obtain ⟨a,ha,u,w⟩ := necessity e
  simp [tag] at ha
  obtain ⟨b,hb,rfl⟩ := ha
  exact ⟨b,hb,u,w⟩

end Ternary.Veery
