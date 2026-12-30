import Ternary.SnowcapLamps

/-! Charging disjoint strips to a single parity lane. -/
namespace Ternary.Snowcap
open Lower Chart
set_option maxHeartbeats 5340000
set_option maxRecDepth 5346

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

variable {S : Charting d}

theorem commute {α : Type} (U : List α) (g : α → Window d → Nat) :
    total U (fun x => census 1 1 (g x)) = census 1 1 (fun w => total U (fun x => g x w)) := by
  induction U with
  | nil => simp [total,census_const]
  | cons x U ih => simp only [total_cons,census_add,ih]

theorem pack_scan (p : Split S V) (t : Bool) (g : Window d → Nat) :
    total V (fun C => scan (S C) t g) ≤ scan (Goldcrest.free d) t g := by
  unfold scan
  rw [commute V (fun C w => lamp (S C) t w * g w)]
  apply census_mono
  intro w
  have h := Nat.mul_le_mul_left (g w) (packed p t w)
  rw [←total_scale] at h
  simp only [Nat.mul_comm _ (g w)]
  exact h

end Ternary.Snowcap
