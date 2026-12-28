import Ternary.CurassowOpen

/-! A single mask majorizing a signal of positive saving must equal it. -/
namespace Ternary.Curassow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird

theorem tight {f : Signal d} (b : Box d) (e : ∀ w, f w≤mark w b)
    (p : 1≤save f) : f=(fun w => mark w b) := by
  let g := fun w => 1+mark w b-f w
  have t (w) : 1≤g w := by have := e w;unfold g;omega
  have a : (fun w => g w+f w)=(fun w => 1+mark w b) := by
    funext w
    have := e w;unfold g;omega
  have k := congrArg (census 1 1) a
  rw [census_add,census_add,census_const,Nat.one_mul,show (1+3*1:Nat)=2*2 by rfl,Nat.mul_pow] at k
  have u : census 1 1 (fun w => mark w b)=2^d := unit_marks b
  rw [u] at k
  have l := Nat.mul_le_mul_left (2^d) p
  rw [Nat.mul_one] at l
  have v := Nat.le_trans l (mass f)
  funext w
  have r := no_extra g t (by omega) w
  unfold g at r
  omega

end Ternary.Curassow
