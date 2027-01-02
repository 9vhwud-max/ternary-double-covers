import Ternary.GentianTruncateLocal

/-! A reversed pair of losses along a singleton direction. -/
namespace Ternary.GentianChannels
open Cycle Lift
set_option maxHeartbeats 17910000
set_option maxRecDepth 17916

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
open GentianWeights
open GentianLedger
open GentianTruncate
def lost (v : Bool) (s e : Side) :=
  if v then clash s e else inLetter e s

def span (v : Bool) (B C : Box n) := events (lost v) B C

theorem atMost (v : Bool) (s e : Side) : lost v s e≤1 := by
  cases v <;> cases s <;> cases e <;> simp [lost,inLetter,clash]
  split <;> decide

theorem off (a : Fin 3) (v : Bool) (e : Side) :
    lost v (.omitOne a) e=0 := by
  cases v <;> cases e <;> rfl

end Ternary.GentianChannels
