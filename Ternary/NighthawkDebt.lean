import Ternary.NighthawkUnion

/-! Clip the last three levels using support separation. -/
namespace Ternary.Nighthawk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}

/-- Executable upper bound on shared rounding, clipped when three positions remain. -/
def debt (S : List α) : (k : Nat) → Nat → (α → Signal (3+k)) → Nat
  | 0,t,f => if t≤1 then 0 else min 1 (spill S f)
  | k+1,t,f => (hits S f+
      Greylag.four (fun x => debt S k (nextTag t x) (lower f x)))/2

variable {r t : Nat} {u : α → Signal (3+r)} {B : List (Box (3+r))}

theorem no_worse (S : List α) (r t) (u : α → Signal (3+r)) :
    debt S r t u≤spill S u := by
  induction r generalizing t with
  | zero =>
    rw [debt];split
    · exact Nat.zero_le _
    exact Nat.min_le_right _ _
  | succ r ih =>
    have y := four_mono (fun x => ih (nextTag t x) (lower u x))
    rw [debt,spill];omega

theorem clipped (h : Ready t S u) (e : Covered S u B) :
    2^(3+r)≤Railbird.base S u+B.length+debt S r t u := by
  induction r generalizing t with
  | zero =>
    rw [debt];split
    · next b => exact safe h.1 e (h.2.2 b)
    have y := pooling h.1 e
    have w := bare h.1 e
    change 8≤_
    omega
  | succ r ih =>
    have v := four_mono (fun x => ih (stays h x) (branch_cover e x))
    rw [four_add,tariffs] at v
    rw [show 2^(3+(r+1))=2^(3+r)*2 from Nat.pow_succ _ _,debt]
    simp only [Greylag.four] at v ⊢
    omega

end Ternary.Nighthawk
