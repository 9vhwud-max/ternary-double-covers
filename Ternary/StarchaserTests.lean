import Ternary.StarchaserFit

/-! The two lane recursions for a general trace function. -/
namespace Ternary.Starchaser
open Lower Chart
set_option maxHeartbeats 5300000
set_option maxRecDepth 5306

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush
open Pitohui

variable {E : Sheet (d+1)} {s : Side}

theorem fixed_lane (h : Fit E B) (q : E.1=some s) (t : Bool) (g : Nat → Nat) :
    2^singles E*scan E t (sheet B g) =
    2*(2^singles E.2*scan E.2 t (sheet (Row B) g)) := by
  rw [scan_split,singles,q]
  have u := const_sum (fit_const h q)
  cases s <;> rename_i a <;>
    rcases show a=0 ∨ a=1 ∨ a=2 by omega with rfl|rfl|rfl <;>
    simp [port,sheet,u,overlap,Side.hit,zed,Nat.pow_succ,Nat.mul_add,
      Nat.mul_assoc,Nat.mul_left_comm (2^singles E.2) 2] <;> unfold sheet <;> omega

theorem fixed_total (h : Constant B s) (g : Nat → Nat) (z : g 0=0)
    (p : ∀ w, g (2*total (Row B) (vol w))=0) :
    census 1 1 (sheet B g)=2*census 1 1 (sheet (Row B) g) := by
  cases s with
  | one a => exact one_count (a:=a) h g z
  | omitOne a =>
    rw [census]
    rcases show a=0 ∨ a=1 ∨ a=2 by omega with rfl|rfl|rfl <;>
      simp [sheet,const_sum h,overlap,Side.hit,z,p,census_add] <;> unfold sheet <;> omega

theorem free_lane (h : Fit E B) (q : E.1=none) (t : Bool) (g : Nat → Nat) :
    scan E t (sheet B g) =
    scan E.2 (!t) (sheet (Row B) (shift g)) +
    (scan E.2 t (sheet (crop (some 0) B) g) +
     scan E.2 t (sheet (crop (some 1) B) g) +
     scan E.2 t (sheet (crop (some 2) B) g)) := by
  rw [scan_split,q]
  simp only [port,Nat.one_mul,sheet,double_sum (fit_free h q),letter_sum]
  rfl

end Ternary.Starchaser
