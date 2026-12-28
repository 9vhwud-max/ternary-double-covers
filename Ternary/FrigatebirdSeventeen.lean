import Ternary.WaxbillSharp

/-! A three-axis bill when a section has at most two point masks. -/
namespace Ternary.Frigatebird
open Lower Chart
set_option maxHeartbeats 2560000
set_option maxRecDepth 4096

open Joint hiding row D
open DawnMix Hillstar Woodhen
variable {A U : List (Box 4)}

def bill (S M : List (Box 3)) :=
    3*C S 1+2*C S 2+5*C M 0+4*C M 1

theorem seventeen {S M : List (Box 3)} (h : Mixed S M)
    (a : C S 0=0) (m : C M 0≤2) :
    17≤bill S M ∧ (bill S M=17 →
      C M 0≤1 ∧ (C M 0=1 → 1≤C M 1) ∧
      (C M 0=1 → C M 1≤1 → C S 1=0 → C S 2=4)) := by
  have p := Woodhen.price3 h
  have q := mass3 h
  have g := no_single h a
  have k := triangle h
  unfold bill
  have r : C M 0=0 ∨ C M 0=1 ∨ C M 0=2 := by omega
  rcases r with e|e|e
  · by_cases u : C S 1=3 <;> omega
  · have u : C S 1=0 ∨ C S 1=2 ∨ C S 1=4 ∨ 6≤C S 1 := by omega
    rcases u with w|w|w|w <;> omega
  · omega

end Ternary.Frigatebird
