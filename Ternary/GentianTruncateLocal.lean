import Ternary.GentianTruncateResidual

/-! A cut inequality on two lists with the same surviving mass. -/
namespace Ternary.GentianTruncate
open Cycle Lift
set_option maxHeartbeats 17900000
set_option maxRecDepth 17906

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
open GentianWeights
open GentianLedger
theorem cut (H : Nat) (f g : α → Nat) (hf : ∀ b, f b≤1) (hg : ∀ b, g b≤1)
    (e : residue U f=residue L g) :
    kept H L+whole H U f≤kept H U+advance H L g := by
  have u := accounting U f hf
  have r := accounting (L.take H) g hg
  have d := prefix_le (H:=H) L g
  have r' : kept H L=residue (L.take H) g+advance H L g := r
  have := room_left H L
  rw [kept_eq H U,whole]
  split <;> omega

end Ternary.GentianTruncate
