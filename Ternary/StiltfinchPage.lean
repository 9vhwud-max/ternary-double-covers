import Ternary.StiltfinchPricing

/-! Evaluate the base price on paired sheets independently of their presentation. -/
namespace Ternary.Stiltfinch
open Lower Chart
set_option maxHeartbeats 6250000
set_option maxRecDepth 6256

open Auk Eider Blackcap Cassowary


def vacantCells (P : Map2) := area (fun x y => bit (P x y) 0)

def slot (m : Nat) (P G Z : Map2) (x y : Ink) :=
  entry (P x y) m (horiz P x) (vert P y) (vacantCells P) (G x y) (Z x y)

def pageCost (m : Nat) (A B : Map2) :=
  area (slot m (joinPage A B) (shade2 A) (tie A B))

theorem flip_cost {A B : Map2} (e : shade2 A=shade2 B) (m : Nat) :
    pageCost m A B=pageCost m B A := by
  have f : tie A B=tie B A := by
    funext x y; simp [tie,bit,eq_comm]
  rw [pageCost,pageCost,join_flip A,e,f]

variable (s t : Order3) (A B : Map2)

theorem vacants_relabel :
    vacantCells (relabel s t A)=vacantCells A :=
  change_area s t (fun x y => bit (A x y) 0)

theorem moved_slot (m : Nat) (P G Z : Map2) :
    slot m (relabel s t P) (relabel s t G) (relabel s t Z)=
      relabel s t (slot m P G Z) := by
  funext x y
  simp only [slot,vacants_relabel,change_row,change_col]
  rfl

theorem moved_cost (m : Nat) :
    pageCost m (relabel s t A) (relabel s t B)=pageCost m A B := by
  unfold pageCost
  exact (congrArg area (moved_slot s t m (joinPage A B) (shade2 A) (tie A B))).trans
    (change_area s t _)

end Ternary.Stiltfinch
