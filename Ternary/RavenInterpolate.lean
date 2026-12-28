import Ternary.RavenSix

/-! An all-rank volume and price bound on the number of broad arcs. -/
namespace Ternary.Raven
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
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}

theorem large (r : Nat) (h : 6≤r) :
    34*(r*r)≤18*2^r+34*r := by
  induction r with
  | zero => contradiction
  | succ r ih =>
    by_cases z : r=5
    · subst r;decide
    have u := ih (by omega)
    have v := Nat.mul_le_mul_right r (show 6≤r by omega)
    rw [Nat.pow_succ,Nat.succ_mul r (r+1),Nat.mul_succ r r];omega

/-- A volume and private-price interpolation, valid in arbitrary dimension. -/
theorem numeric (r n e : Nat) (p : e+r≤r*r) (s : n<6 → e=0)
    (f : n=6 → r=4 → e≤10) (g : n=6 → r=5 → e≤14) :
    34*e≤3*(2^r*n)+12*(n-1) := by
  by_cases l : n<6
  · rw [s l];exact Nat.zero_le _
  by_cases k : 6≤r
  · have y := large r k
    have := Nat.mul_le_mul_left (2^r) (show 6≤n by omega)
    omega
  rcases show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem individual (p : Panel (a::A)) (t : Twice (a::A)) :
    34*arcs (a::A)≤3*(2^pairs a*(a::A).length)+12*((a::A).length-1) :=
  numeric _ _ _ (arc_bound p List.mem_cons_self) (fun n => short_zero n)
    (four_six p t) (five_six p t)

end Ternary.Raven
