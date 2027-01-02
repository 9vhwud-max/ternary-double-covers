import Ternary.KolkwitziaEqualPairs

/-! Equal off-diagonal readings of two last entries. -/
namespace Ternary.KolkwitziaEqual
open Cycle Lift
set_option maxHeartbeats 19340000
set_option maxRecDepth 19346

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLookup KolkwitziaScore KolkwitziaSquare

theorem same_table (X : List α) (V : α → Prop) (y : List α) {C : List β}
    {f : InkAt α β} (v : Coloured C f) :
    (total X (fun z => test (V z)))^2 ≤ toll C.length y.length *
      over X V (fun z w => test (traceWord f y z=traceWord f y w)) := by
  have b := colour_collision X _ (traceWord f y) (fun z _ => legal v y z)
    (fun z => test (V z))
  rw [sample_card] at b
  unfold bucket at b
  have e (z w : α) : test (traceWord f y w=traceWord f y z)*test (V w)=
      test (V w)*test (traceWord f y z=traceWord f y w) := by
    rw [eq_comm (a:=traceWord f y w) (b:=traceWord f y z),Nat.mul_comm]
  simp only [e] at b
  exact b

end Ternary.KolkwitziaEqual
