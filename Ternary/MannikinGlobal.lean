import Ternary.MannikinSwitch

/-! Odd-lane prices of ordinary groups with and without singletons. -/
namespace Ternary.Mannikin
open Lower Chart
set_option maxHeartbeats 5360000
set_option maxRecDepth 5366

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush
open Pitohui
open Starchaser
open Moonbird
open Humminghawk
open Dawncaller
open Snowcap
open Ricebird

theorem positive_odd (h : Fit e A) (z : 0<singles e) :
    2*scan (Goldcrest.free d) true (bit A)=CometCore.weight A := by
  have u : scan (Goldcrest.free d) false (bit A)=scan (Goldcrest.free d) true (bit A) :=
    vanish h z high rfl
  have t := lanes (bit A)
  rw [u] at t
  rw [Nat.two_mul];exact t

theorem pure_odd (h : Fit e A) (z : singles e=0) (p : Twice A) :
    2*scan (Goldcrest.free d) true (bit A)+2^d*A.length=2*CometCore.weight A := by
  have t := exact_lanes (fit_pure h z) p
  simp only [free_singles,Nat.pow_zero,Nat.one_mul] at t
  omega

end Ternary.Mannikin
