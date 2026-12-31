import Ternary.RosejayRigid

/-! All five mixed differences are nonzero on every binary pattern. -/
namespace Ternary.Rosejay
open Cycle Lift
set_option maxHeartbeats 7110000
set_option maxRecDepth 7116

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}
open Juniperjay
open Skyjay
open Fawnjay

theorem all_nonzero {W : Labels d} {g : Ledger d} {e : Colors d} {i j : Fin d}
    {t : Slot} (h : Covers W g k) (r : Sparse W e) (q : Interaction W g e t i j)
    (v : Varies W) (u : Slot) (x : Bits d) :
    bend (g u) i j x≠0 := by
  obtain ⟨y,a⟩ := q.2.2.2
  have p : impact W g i j (paint (W t) y) t≠0 := by
    simpa only [impact,observe_paint] using a
  let z := paint (W u) x
  have m : impact W g i j z t≠0 := by rw [fixed h r q v z (paint (W t) y)]; exact p
  have n : impact W g i j z u≠0 := by
    by_cases s : u=t
    · rw [s]; exact m
    have e := linked h r q z s
    omega
  simpa only [impact,z,observe_paint] using n

theorem contrast_count (f : Bits d → Nat) (i j : Fin d) (x : Bits d) (e : bend f i j x≠0) :
    1 ≤ f (put (put x j true) i true)+f (put (put x j true) i false)+
      f (put (put x j false) i true)+f (put (put x j false) i false) := by
  unfold bend slope at e
  omega

end Ternary.Rosejay
