import Ternary.LobeliaCostCycle

/-! Invariance of the two line parity readings. -/
namespace Ternary.LobeliaSorted
open Cycle Lift
set_option maxHeartbeats 16950000
set_option maxRecDepth 16956

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
open LobeliaBid
open LobeliaPaired
open LobeliaCells
open LobeliaFloors
open LobeliaParity
open LobeliaCost
variable (s t u : Order3) (F : Map3)

theorem offer_move (c : Ink) :
    pageZ (offer (change s t u F)) c=relabel s t (pageZ (offer F) (u.atOld c)) := by
  have hp : pageZ (change s t u F) c=relabel s t (pageZ F (u.atOld c)) := rfl
  have hY (y : Ink) : throughY (change s t u F) y=relabel u s (throughY F (t.atOld y)) := rfl
  have hX (x : Ink) : throughX (change s t u F) x=relabel u t (throughX F (s.atOld x)) := rfl
  have hs (P : Map2) : shade2 (relabel s t P)=relabel s t (shade2 P) := rfl
  funext x y
  change offer (change s t u F) x y c=offer F (s.atOld x) (t.atOld y) (u.atOld c)
  simp only [offer,hp,hX,hY,change_balance,change_depth,hs,moved_slot,mass2,change_area,change_row,change_col]
  rfl

theorem side_move : sideSum (change s t u F)=sideSum F := by
  unfold sideSum volume3
  simp only [offer_move,change_area]
  exact u.sum (fun a => area (pageZ (offer F) a))

theorem total_move : allSum (change s t u F)=allSum F := by
  unfold allSum
  rw [side_move,show turn (change s t u F)=change t u s (turn F) from rfl,side_move,
    show turn (change t u s (turn F))=change u s t (turn (turn F)) from rfl,side_move]

end Ternary.LobeliaSorted
