import Ternary.PetrelCentres

/-! Two five-dimensional prices for simultaneous application. The second retains the top count. -/
namespace Ternary.Petrel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s r i j k : Fin d} {v w : Z}

open Ibis

variable {A : List (Box 6)} {B : List (Box 5)}
variable {u₀ r₀ s₀ : Fin 6}


def gap (B : List (Box 5)) := Skylark.weight B - 46
def price (B : List (Box 5)) := 3*C B 2+4*C B 1
def premium (B : List (Box 5)) := 2*C B 2+3*C B 1+4*gap B

theorem gap_eq (h : Double B) : gap B+46=Skylark.weight B :=
  Nat.sub_add_cancel (Skylark.top h)

theorem free (h : Double B) (a : C B 0=0) :
    36≤price B ∧ 29≤premium B ∧ (C B 1=7 → 4≤C B 2) ∧
    (C B 1=3 → 8≤C B 2 ∧ 10≤C B 2+2*gap B) := by
  have u := mod32 h
  have v := base_price h
  have w := bands h
  unfold Bands at w
  have y : C B 1=7 → 4≤C B 2 := by
    intro b
    have := Avocet.seven (by decide) h a b; omega
  have g : C B 1=3 → 8≤C B 2 ∧ 10≤C B 2+2*gap B := by
    intro b
    obtain ⟨s,p,r⟩ := star h a b
    have t := (matching_bound h a p r).1
    by_cases q : Skylark.weight B=46
    · have := Harrier.cut_min h (.inl ⟨a,b⟩) q; omega
    have := gap_eq h; omega
  refine ⟨?_,?_,y,g⟩
  all_goals
    simp only [price,premium]
    omega

theorem paid (h : Double B) (a : C B 0=2) :
    (C B 1=0 → 11≤C B 2 ∧ 13≤C B 2+2*gap B) ∧ (C B 1=2 → 8≤C B 2) := by
  have p := mod32 h
  constructor
  · intro b
    have w := (shifted_square h a b).1
    by_cases e : C B 2=11
    · have u := Skylark.five h a b e
      have t := Skylark.weight_scale h
      unfold Skylark.low at t
      have := gap_eq h; omega
    omega
  intro b
  have := Avocet.two_two h a b; omega

theorem simple (h : Double B) (a : C B 0=2) (u : ∀ i, Xi B i≤1) :
    (C B 1=2 → 10≤C B 2) ∧ (C B 1=4 → 7≤C B 2) := by
  have p := mod32 h
  have t := units h (by omega) u
  omega

end Ternary.Petrel
