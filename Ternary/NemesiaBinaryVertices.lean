import Ternary.NemesiaRealizeTransfer

/-! Enumerate all binary words with no identification of labels. -/
namespace Ternary.NemesiaBinary
open Cycle Lift
set_option maxHeartbeats 20790000
set_option maxRecDepth 20796

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}
open NemesiaLabel
open NemesiaEncode
open NemesiaWord
open NemesiaPoint
open NemesiaMatch
open NemesiaRealize

abbrev Key := Word Bool

def putBit (b : Bool) (w : Key n) : Key (n+1) := (b,w)

def keys : (n : Nat) → List (Key n)
  | 0 => [()]
  | n+1 => (keys n).map (putBit false) ++ (keys n).map (putBit true)

theorem size (n : Nat) : (keys n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [keys,ih,Nat.pow_succ,Nat.mul_two]

end Ternary.NemesiaBinary
