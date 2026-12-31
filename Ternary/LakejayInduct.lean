import Ternary.LakejayFreeze

/-! Induction on the number of open tests. -/
namespace Ternary.Lakejay
open Cycle Lift
set_option maxHeartbeats 7400000
set_option maxRecDepth 7406

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord MatrixAt)
open Marshjay (cut)
open Larkjay (put self other same twice swap)
open Greenjay (mulAll rest)
variable {d k : Nat}

def Ready (G : Fin d → Fin d → Prop) (r : Flags d) :=
  ∀ i j, i<j → r i=none → r j=none → G i j

theorem extend (G : Fin d → Fin d → Prop) (F : Board d)
    (base : ∀ r, Ready G r → F r=0)
    (step : ∀ i j, i<j → ¬G i j → ∀ r : Flags d,
      r i=none → r j=none → diff j (diff i F) r=0) (r : Flags d) :
    F r=0 := by
  suffices u : ∀ n, ∀ s : Flags d, count s≤n → F s=0 from u _ r (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro s h
    apply base
    intro i _ _ a _
    have t := decrease s i 0 a
    omega
  | succ n ih =>
    intro s h
    apply Classical.byContradiction
    intro v
    apply v
    apply base
    intro i j l p q
    apply Classical.byContradiction
    intro b
    exact v (frozen_zero F s i j (Fin.ne_of_lt l) p q (step i j l b s p q)
      (fun t e => ih t (by omega)))

theorem linear (i j : Fin d) (F G : Board d) (a b : Int) (r : Flags d) :
    diff j (diff i (fun s => a*F s+b*G s)) r =
      a*diff j (diff i F) r+b*diff j (diff i G) r := by
  simp only [diff,total,Int.mul_sub,Int.mul_add]
  omega

end Ternary.Lakejay
