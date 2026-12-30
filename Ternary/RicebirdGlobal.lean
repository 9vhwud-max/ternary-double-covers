import Ternary.SnowcapPacking

/-! The unrestricted odd lane has a known cardinality. -/
namespace Ternary.Ricebird
open Lower Chart
set_option maxHeartbeats 5350000
set_option maxRecDepth 5356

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

theorem free_singles (d : Nat) : singles (Goldcrest.free d)=0 := by
  induction d with
  | zero => rfl
  | succ d ih => simpa [singles,Goldcrest.free] using ih

theorem free_full (d : Nat) (w : Window d) : strip (Goldcrest.free d) w=1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [strip_succ,Goldcrest.free]
    exact (Nat.one_mul _).trans (ih w.2)

theorem lanes (g : Window d → Nat) :
    scan (Goldcrest.free d) false g+scan (Goldcrest.free d) true g=census 1 1 g := by
  unfold scan
  rw [←census_add]
  apply congrArg (census 1 1)
  funext w
  rw [←Nat.add_mul,show lamp (Goldcrest.free d) false w+lamp (Goldcrest.free d) true w=1
    from free_full d w,Nat.one_mul]

theorem odd_size (d : Nat) :
    2*scan (Goldcrest.free d) true (fun _ => 1)+2^d=2^d*2^d := by
  have a := balance (Goldcrest.free d)
  rw [free_singles,Nat.pow_zero,Nat.one_mul,Nat.one_mul] at a
  have b := lanes (d:=d) (fun _ => 1)
  rw [census_const,Nat.one_mul] at b
  rw [←Nat.mul_pow]
  change _=(1+3*1)^d
  omega

end Ternary.Ricebird
