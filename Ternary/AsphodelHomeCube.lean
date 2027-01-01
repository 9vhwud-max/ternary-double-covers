import Ternary.AsphodelHomeIndicator

/-! Leave the unused row attached to each failed comparison. -/
namespace Ternary.AsphodelHome
open Cycle Lift
set_option maxHeartbeats 15820000
set_option maxRecDepth 15826

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open Tigerfinch Topaza AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelSpill
open AsphodelClash (localized)
open AsphodelWitness AsphodelFuse
variable {g : Box d} {m : Fin d} {p q R : Nat}
open AsphodelTrigger
open AsphodelOpen
open AsphodelMarks
open AsphodelPaths
theorem three_terms (L : List (Box d)) (R q : Nat) (t : Ink)
    (z : Window d) (b : Box d) (i k l m : Fin d) :
    marked L R q t z b i k * marked L R q t z b i l * marked L R q t z b i m ≤
      survivor L R q t z b i k l m +
      exceptionCost L R q i k l z * marked L R q t z b i m +
      exceptionCost L R q i k m z * marked L R q t z b i l +
      marked L R q t z b i k * exceptionCost L R q i l m z := by
  by_cases x : SameOwner L R q t z b i k
  case neg => simp only [if_absent x,Nat.zero_mul,Nat.zero_le]
  by_cases y : SameOwner L R q t z b i l
  case neg => simp only [if_absent y,Nat.mul_zero,Nat.zero_mul,Nat.zero_le]
  by_cases w : SameOwner L R q t z b i m
  case neg => simp only [if_absent w,Nat.mul_zero,Nat.zero_le]
  simp only [if_present x,if_present y,if_present w,Nat.one_mul,Nat.mul_one]
  by_cases a : exceptionCost L R q i k l z=0
  case neg => omega
  by_cases c : exceptionCost L R q i k m z=0
  case neg => omega
  by_cases e : exceptionCost L R q i l m z=0
  case neg => omega
  have u : Common L R q t z b k l m i :=
    ⟨x,y,w,safe_of_zero a,safe_of_zero c,safe_of_zero e⟩
  rw [keep_one u]
  omega

end Ternary.AsphodelHome
