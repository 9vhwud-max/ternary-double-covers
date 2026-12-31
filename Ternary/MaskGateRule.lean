import Ternary.PriceSplitEscape

/-! A two-unit charge with a persistent loss condition. -/
namespace Ternary.MaskGate
open Cycle Lift
set_option maxHeartbeats 8770000
set_option maxRecDepth 8776

open Marshjay
open Larkjay (put same)
variable {d : Nat}
def Sub (x y : Bits d) := ∀ i, x i=true → y i=true

structure Rule (h : Bits d → Nat) : Prop where
  cap : ∀ x, h x≤2
  lock : ∀ x i, x i=false → h x=2 → h (put x i true)=2
  drop : ∀ x y i, x i=false → y i=false → Sub x y →
    h x=1 → h (put x i true)=0 → 0<h y

def bot : Bits d := fun _ => false

def top : Bits d := fun _ => true

theorem compare (y : Bits d) : Sub bot y := fun _ a => by cases a

theorem split (y : Bits d) (b : Bool) (i : Fin d) :
    put (grow b y) i.succ true=grow b (put y i true) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [put,grow,Ne.symm (Fin.succ_ne_zero i)]
  | succ k => simp [put,grow]

end Ternary.MaskGate
