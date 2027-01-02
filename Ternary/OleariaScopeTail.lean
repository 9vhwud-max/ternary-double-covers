import Ternary.OleariaScopeBlock

/-! Pass the properness needed for the first class through any section. -/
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

theorem tail (h : Block k (c::C) X Y) (t : Fin 3) :
    Block k C (X.filter (c t)) (Y.filter (c t)) :=
  ⟨step_at h.1 t,NemesiaSupport.tail_good h.2 _⟩

end Ternary.OleariaScope
