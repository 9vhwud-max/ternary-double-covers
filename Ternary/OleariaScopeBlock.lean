import Ternary.OleariaRateTwo

/-! Synchronize proper columns with an exact multiplicity. -/
namespace Ternary.OleariaScope
open Cycle Lift
set_option maxHeartbeats 21570000
set_option maxRecDepth 21576

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail NerineTwo NerineWide NerineExact NerineSignal
open OleariaShare OleariaLocal OleariaFace OleariaTrigger
variable {U V : List (Box d)}

def Block (k : Nat) (C : List (Col α)) (X Y : List α) :=
  Rail k C X Y ∧ Proper C X

theorem actual (h : Double (U++V)) (e : Synced U V) :
    Block 2 (columns d) U V :=
  ⟨rail h e,NemesiaWord.proper (NerineEscort.match_all _ _)⟩

end Ternary.OleariaScope
