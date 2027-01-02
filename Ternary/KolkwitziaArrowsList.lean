import Ternary.FreesiaEnvelopeTail

/-! Count the two orders of every distinct pair of positions. -/
namespace Ternary.KolkwitziaArrows
open Cycle Lift
set_option maxHeartbeats 19290000
set_option maxRecDepth 19296

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount

def arrows : List α → List (α × α)
  | [] => []
  | a::x => x.map (fun i => (a,i)) ++ x.map (fun i => (i,a)) ++ arrows x

theorem size (x : List α) : (arrows x).length=2*FreesiaScale.cost x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    simp only [arrows,List.length_append,List.length_map,List.length_cons,FreesiaScale.cost,ih]
    omega

end Ternary.KolkwitziaArrows
