import Ternary.NemesiaCubeClosed

/-! Prefixing the same bit preserves distinctness. -/
namespace Ternary.NemesiaCopy
open Cycle Lift
set_option maxHeartbeats 20810000
set_option maxRecDepth 20816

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
open NemesiaBinary
open NemesiaCube

theorem prefix_free (t : Bool) (W : List (Key n)) (h : W.Nodup) :
    (W.map (putBit t)).Nodup := by
  induction W with
  | nil => simp
  | cons a W ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih v⟩
    intro b
    obtain ⟨z,hz,e⟩ := List.mem_map.mp b
    have r : z=a := congrArg Prod.snd e
    exact u (r ▸ hz)

end Ternary.NemesiaCopy
