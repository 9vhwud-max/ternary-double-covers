import Ternary.SkyjayCorners

/-! The contrast summed over all five records is zero. -/
namespace Ternary.Skyjay
open Cycle Lift
set_option maxHeartbeats 7090000
set_option maxRecDepth 7096

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}
open Juniperjay

def impact (W : Labels d) (g : Ledger d) (i j : Fin d) (x : Colors d)
    (t : Slot) : Int :=
  bend (g t) i j (observe (W t) x)

theorem conserved (W : Labels d) (g : Ledger d) (h : Covers W g k)
    (x : Colors d) (i j : Fin d) (a b c e : Hue) :
    signed (fun u => contrast (W u) (g u) x i j a b c e)=0 := by
  have p (s t : Hue) : signed (fun r => cell (W r) (g r) x i j s t)=k := by
    have z := congrArg (fun n : Nat => (n : Int)) (h (put (put x j t) i s))
    simpa only [five,signed,cell,Int.natCast_add] using z
  have q := p a b
  have r := p c b
  have s := p a e
  have t := p c e
  simp only [signed,contrast] at *
  omega

def counterpart (W : Labels d) (i j : Fin d) (a b : Hue) (t : Slot) :=
  W t i=a ∧ W t j=b

theorem primary (W : Labels d) (g : Ledger d) (i j : Fin d)
    (t : Slot) (x : Colors d) (a b : Hue) (u : a≠W t i) (v : b≠W t j) :
    contrast (W t) (g t) x i j (W t i) (W t j) a b=impact W g i j x t :=
  direct _ _ _ _ _ _ _ _ _ rfl rfl u v

end Ternary.Skyjay
