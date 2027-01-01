import Ternary.LobeliaCostSides

/-! A sufficient condition for one orientation to pay. -/
namespace Ternary.LobeliaCost
open Cycle Lift
set_option maxHeartbeats 16940000
set_option maxRecDepth 16946

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
open LobeliaBid
open LobeliaPaired
open LobeliaCells
open LobeliaFloors
open LobeliaParity
variable {F : Map3} {T : Family}

theorem on_page (h : represents F T) (c : Ink) :
    ledger (T (c+1)) (T (c+2))≤area (pageZ (offer F) c) := by
  obtain ⟨u,v,w⟩ := Xantus.turn c
  have ab := h.parity _ _ _ (Ne.symm u) (Ne.symm v) w
  let P := pageZ F c
  have ht : area (slot (mass2 P) P (shade2 (depth F)) (balance F c)) ≤
      area (pageZ (offer F) c) :=
    grid_le (fun _ _ => Nat.le_add_right _ _)
  unfold P at ht
  rw [h.edge _ _ _ (Ne.symm u) (Ne.symm v) w,h.tie c,h.page _ _ _ (Ne.symm u) (Ne.symm v) w,
    ab.mass] at ht
  exact ht

theorem on_side (h : represents F T) (m : Large (T 0).length (T 1).length (T 2).length) : 27*fund ≤ sideSum F := by
  have ab := h.parity 2 0 1 (by decide) (by decide) (by decide)
  have bc := h.parity 0 1 2 (by decide) (by decide) (by decide)
  have ht := three_pages ab bc m
  have f : ledger (T 1) (T 2)≤area (pageZ (offer F) 0) := on_page h 0
  have g : ledger (T 2) (T 0)≤area (pageZ (offer F) 1) := on_page h 1
  have j : ledger (T 0) (T 1)≤area (pageZ (offer F) 2) := on_page h 2
  rw [sideSum,volume3,sum3]
  omega

end Ternary.LobeliaCost
