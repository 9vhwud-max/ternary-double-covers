import Ternary.BricktailTriple

/-! Nonnegative extra squares and the high-mass grid bound. -/
namespace Ternary.Tricolour
open Lower Chart
set_option maxHeartbeats 6280000
set_option maxRecDepth 6286

open Auk Eider Blackcap Cassowary
open Stiltfinch
open Dovelet
open Bricktail

/-- The other two pages are written with the distinguished axis first. -/
def throughY (F : Map3) (y : Ink) : Map2 := fun z x => F x y z

def throughX (F : Map3) (x : Ink) : Map2 := fun z y => F x y z

def offer (F : Map3) (x y z : Ink) :=
  let P := pageZ F z
  slot (mass2 P) P (shade2 (depth F)) (balance F z) x y +
    spread (depth F x y) (mass2 (throughY F y)) (mass2 (throughX F x))

def sideSum (F : Map3) := volume3 (offer F)
def allSum (F : Map3) := sideSum F+sideSum (turn F)+sideSum (turn (turn F))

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

theorem on_side (h : represents F T) (m : 9≤size T) : 27*fund ≤ sideSum F := by
  have ab := h.parity 2 0 1 (by decide) (by decide) (by decide)
  have bc := h.parity 0 1 2 (by decide) (by decide) (by decide)
  have ht := three_pages ab bc m
  have f : ledger (T 1) (T 2)≤area (pageZ (offer F) 0) := on_page h 0
  have g : ledger (T 2) (T 0)≤area (pageZ (offer F) 1) := on_page h 1
  have j : ledger (T 0) (T 1)≤area (pageZ (offer F) 2) := on_page h 2
  rw [sideSum,volume3,sum3]
  omega

theorem high_side (h : Eider.Realized F) (m : 36≤volume3 F) :
    27*fund ≤ sideSum F := by
  obtain ⟨α,l,u,v,w,hp⟩ := h
  have ht := in_groups u v w hp
  exact on_side ht (by rw [ht.volume] at m; omega)

theorem high_total (h : Eider.Realized F) (m : 36≤volume3 F) :
    81*fund ≤ allSum F := by
  have a := high_side h m
  have b := high_side h.rotate (by rw [volume_rotate]; exact m)
  have c := high_side h.rotate.rotate (by rw [volume_rotate,volume_rotate]; exact m)
  unfold allSum; omega

end Ternary.Tricolour
