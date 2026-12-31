import Ternary.PearlwingMixed

/-! The unbiased test in function coordinates. -/
namespace Ternary.Tanglejay
open Cycle Lift
set_option maxHeartbeats 7420000
set_option maxRecDepth 7426

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord MatrixAt)
open Marshjay (cut)
open Larkjay (put self other same twice swap)
open Greenjay (mulAll rest)
variable {d k : Nat}
open Lakejay
open Greenjay (two_factors)
open Pearlwing
open Firejay (Book Query level value quiet)
open Mistjay (charge)

def unitBias : Woodjay.Bias where
  w := fun _ => 1
  M := 3
  pivot := 0
  sum := rfl
  pos := by decide
  cap := by decide
  tied := by decide

def uniform (n : Nat) : Book n := Beachjay.install (fun _ => unitBias)

def choose : Bool → Query → Side → Nat
  | true => Query.hi
  | false => Query.lo

def bill (u : Bool) (a : Flag) (s : Side) : Int :=
  choose u ((Beachjay.menu unitBias).test a) s

def rate (a : Flag) : Int := ((Beachjay.menu unitBias).test a).size

def layout (b : Box d) (u : Bool) : Grid d :=
  fun i a => bill u a (coord b i)

theorem rate_zero : slope rate=0 := by decide

theorem gap (s : Side) (u : Bool) :
    slope (fun a => bill u a s) = if u then sign s else -sign s := by
  cases s <;> rename_i c <;> revert c u <;> decide

theorem pair (s t : Side) (u : Bool) :
    slope (fun a => bill u a s)*slope (fun a => bill u a t)=sign s*sign t := by
  rw [gap,gap]
  cases u <;> simp [Int.neg_mul_neg]

/-- On each of the three complementary pairs the same total is paid. -/
def Fair (f : Side → Int) :=
  ∃ m : Int, ∀ a, f (.one a)+f (.omitOne a)=m

theorem fair (u : Bool) (a : Flag) : Fair (bill u a) := by
  refine ⟨rate a,?_⟩
  cases a with
  | none => revert u; decide
  | some b => revert u b; decide

end Ternary.Tanglejay
