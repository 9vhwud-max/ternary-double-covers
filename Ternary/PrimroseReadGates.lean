import Ternary.PrimroseLevelShape

/-! Track the actual trits of a point. -/
namespace Ternary.PrimroseRead
open Cycle Lift
set_option maxHeartbeats 23460000
set_option maxRecDepth 23466

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimroseCover PrimroseGap PrimroseLevel PrimroseHalf PrimroseGuard
open NerineTransfer NerineJoin
variable {B : α → Box d} {c : Col α} {t : Fin 3}
def gates : {d : Nat} → (α → Box d) → Point d → List (α → Bool)
  | 0,_,_ => []
  | _+1,B,x => (fun z => accepts (B z).1 x.1)::gates (fun z => (B z).2) x.2

theorem open_head (B : α → Box (d+1)) (t : Fin 3) (x : Point d) :
    gates B (t,x)=(fun z => accepts (B z).1 t)::gates (fun z => (B z).2) x := rfl

end Ternary.PrimroseRead
