import Ternary.TagLiftBonus

/-! Lift a strict theorem for all-full profiles with a quantitative bonus. -/
namespace Ternary.TagLift
open Cycle Lift
set_option maxHeartbeats 7650000
set_option maxRecDepth 7656

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord)
open Rainjay (alt away alternatives)
open Snowjay (word)
open Marshjay (Colors)
open Chart (axis shrink restrictList restrict_double)
variable {d : Nat}
open Suncrest (old Full absent label)
open Rushjay (Cap)
open Suncrest (source)
open TagCore (Matches CoreCap)

/-- A property checked on all-full lists, and preserved in slices at non-full sites. -/
def Lifts (P : (n : Nat) → List (Box n) → Prop) :=
  (∀ n (L : List (Box n)), P n L → Double L → (∀ i, Full L i) → 2^n<L.length) ∧
  (∀ n (L : List (Box (n+1))), P (n+1) L → ∀ i, ¬Full L i →
      ∀ x, P n (restrictList L i x))

theorem promote {P : (n : Nat) → List (Box n) → Prop} (h : Lifts P)
    {L : List (Box d)} (p : P d L) (c : Double L)
    (s : Selection d) (f : free L s) : 2^d+bonus s≤L.length := by
  induction d with
  | zero =>
    have t := h.1 0 L p c (fun i => Fin.elim0 i)
    exact t
  | succ d ih =>
    by_cases m : ∃ i, ¬Full L i
    · obtain ⟨i,r⟩ := m
      obtain ⟨a,u⟩ := absent r
      have w (x : Hue) := ih (h.2 d L p i r x) (restrict_double c i x)
        (pull s i) (remains f i x)
      have t := Nat.add_le_add (w (alt a false)) (w (alt a true))
      rw [TagRemoval.exact_sum u] at t
      rw [divide s i,Nat.pow_succ]
      split <;> omega
    have g (i : Fin (d+1)) : Full L i :=
      Classical.byContradiction fun q => m ⟨i,q⟩
    rw [none_set s (fun i w => f _ w (g i))]
    exact h.1 _ L p c g

end Ternary.TagLift
