import Ternary.ReedjayRare

/-! Sample all points avoiding the rare letter everywhere. -/
namespace Ternary.Reedjay
open Cycle Lift
set_option maxHeartbeats 7070000
set_option maxRecDepth 7076

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay

def Sparse (W : Labels d) (e : Colors d) :=
  ∀ i, Rare (fun t => W t i) (e i)

def special (e w : Colors d) : Bits d := fun i => decide (w i=e i)

theorem choice (W : Labels d) : ∃ e, Sparse W e := by
  have h (i : Fin d) := rare_letter (fun t => W t i)
  exact ⟨fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩

theorem unique {W : Labels d} {e : Colors d} (h : Sparse W e)
    {t u : Slot} {i : Fin d} (m : special e (W t) i=true) (n : u≠t) :
    W u i≠W t i := by
  have a : W t i=e i := of_decide_eq_true m
  exact fun k => n (h i u t (k.trans a) a)

theorem rule (a c : Hue) (b : Bool) :
    decide (alt c b=a) =
      (if decide (a=c) then false else xor (decide (alt c false=a)) b) := by
  revert a c b
  decide

def sample (e : Colors d) (x : Bits d) : Colors d := fun i => alt (e i) (x i)

theorem read_sample (e w : Colors d) (x : Bits d) :
    observe w (sample e x)=
      erase (special e w) (shift (fun i => decide (alt (e i) false=w i)) x) := by
  funext i
  exact rule (w i) (e i) (x i)

end Ternary.Reedjay
