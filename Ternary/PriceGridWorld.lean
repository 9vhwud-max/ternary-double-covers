import Ternary.PriceOrderSilent

/-! Summing equality readings over the physical ternary cube. -/
namespace Ternary.PriceGrid
open Cycle Lift
set_option maxHeartbeats 8550000
set_option maxRecDepth 8556

open Rustywing (Hue)
open Marshjay
open Larkjay
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Fernjay (Flat slope bend erase mirror)
open Bronzejay (Six Atlas Twice)
open TagProjection
open TagMass (total)
open TagAngle (Linear)
open BalanceCost (upper)
variable {d : Nat}
def world : {n : Nat} → (Colors n → Nat) → Nat
  | 0,f => f (fun _ => 0)
  | _+1,f => world (fun x => f (grow 0 x))+world (fun x => f (grow 1 x))+
      world (fun x => f (grow 2 x))

theorem add (f g : Colors d → Nat) :
    world (fun x => f x+g x)=world f+world g := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [world,ih]; omega

theorem const (c : Nat) : world (n:=d) (fun _ => c)=3^d*c := by
  induction d with
  | zero => simp [world]
  | succ d ih =>
    simp only [world,ih,Nat.pow_succ]
    grind

def bias : {n : Nat} → (Bits n → Nat) → Nat
  | 0,f => f (fun _ => false)
  | _+1,f => 2*bias (fun x => f (grow false x))+bias (fun x => f (grow true x))

theorem split (w : Colors (d+1)) (a : Hue) (x : Colors d) :
    observe w (grow a x)=grow (decide (a=w 0)) (observe (cut w) x) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [observe,start]
  | succ i => simp [observe,tail,cut]; rfl

end Ternary.PriceGrid
