import Ternary.RainjaySlots

/-! Read the binary match pattern of a ternary point. -/
namespace Ternary.Rainjay
open Cycle Lift
set_option maxHeartbeats 7060000
set_option maxRecDepth 7066

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay

def observe (w x : Colors d) : Bits d := fun i => decide (x i=w i)

def cost (g : Ledger d) := five (fun t => area (g t))

def Covers (W : Labels d) (g : Ledger d) (k : Nat) :=
  ∀ x : Colors d, five (fun t => g t (observe (W t) x))=k

/-- Two different letters from the one fixed by a tag. -/
def alt (c : Hue) (b : Bool) : Hue :=
  if c=0 then (if b then 1 else 2) else if c=1 then (if b then 2 else 0)
    else (if b then 0 else 1)

theorem away (c : Hue) (b : Bool) : alt c b≠c := by revert c b; decide

theorem alt_inj (c : Hue) (b e : Bool) (h : alt c b=alt c e) : b=e := by
  revert c b e
  decide

theorem alternatives (c a : Hue) (h : a≠c) :
    a=alt c false ∨ a=alt c true := by revert c a; decide

def paint (w : Colors d) (x : Bits d) : Colors d :=
  fun i => if x i then w i else alt (w i) false

theorem observe_paint (w : Colors d) (x : Bits d) :
    observe w (paint w x)=x := by
  funext i
  cases v : x i <;> simp [observe,paint,v,away]

theorem see_edit (w x : Colors d) (i : Fin d) (a : Hue) :
    observe w (put x i a)=put (observe w x) i (decide (a=w i)) := by
  funext j
  by_cases h : j=i <;> simp [observe,put,h]

end Ternary.Rainjay
