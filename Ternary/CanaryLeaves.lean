import Ternary.CanarySweep

/-! Record the twelve labelled possibilities to be checked at a second pair of axes. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest)
open Spruce (Rib)
variable {p q x y z : Seat}
structure Leaf where
  p : Seat
  q : Seat
  r : End4

def same (u v : Leaf) := alike u.p v.p && alike u.q v.q &&
  decide (u.r.a=v.r.a ∧ u.r.b=v.r.b ∧ u.r.c=v.r.c ∧ u.r.d=v.r.d)

theorem same_iff {u v : Leaf} : same u v=true ↔ u=v := by
  rcases u with ⟨p,q,⟨a,b,c,d⟩⟩
  rcases v with ⟨w,y,⟨e,f,g,h⟩⟩
  simp [same,alike_iff,and_assoc]

def leaf0 : Leaf :=
  ⟨⟨0,⟨0,0,4,3,0,0,3,4,0,0⟩⟩,⟨0,⟨0,0,0,3,4,0,0,0,0,0⟩⟩,⟨0,0,0,0⟩⟩
def leaf1 : Leaf :=
  ⟨⟨0,⟨0,4,0,3,0,0,3,4,0,0⟩⟩,⟨0,⟨0,0,0,3,0,4,0,0,0,0⟩⟩,⟨0,0,0,0⟩⟩
def leaf2 : Leaf :=
  ⟨⟨0,⟨5,0,0,0,0,0,3,4,0,0⟩⟩,⟨0,⟨0,0,0,4,0,0,0,4,0,0⟩⟩,⟨2,0,0,0⟩⟩
def leaf3 : Leaf :=
  ⟨⟨0,⟨0,0,0,3,0,3,0,4,0,0⟩⟩,⟨2,⟨0,0,0,0,4,0,0,0,0,4⟩⟩,⟨0,0,4,0⟩⟩
def leaf4 : Leaf :=
  ⟨⟨2,⟨0,0,0,0,0,4,2,2,4,0⟩⟩,⟨2,⟨0,0,0,0,0,0,3,3,0,0⟩⟩,⟨0,0,0,0⟩⟩
def leaf5 : Leaf :=
  ⟨⟨2,⟨0,0,0,0,4,0,2,2,0,4⟩⟩,⟨2,⟨0,0,0,0,0,0,3,3,0,0⟩⟩,⟨0,0,0,0⟩⟩
def leaf6 : Leaf :=
  ⟨⟨2,⟨0,0,0,0,0,2,4,4,2,0⟩⟩,⟨2,⟨0,0,0,0,0,3,0,0,3,0⟩⟩,⟨0,0,0,0⟩⟩
def leaf7 : Leaf :=
  ⟨⟨2,⟨0,0,0,0,2,0,4,4,0,2⟩⟩,⟨2,⟨0,0,0,0,3,0,0,0,0,3⟩⟩,⟨0,0,0,0⟩⟩
def leaf8 : Leaf :=
  ⟨⟨0,⟨0,0,0,0,0,0,4,4,0,0⟩⟩,⟨5,⟨0,0,0,3,0,0,0,0,0,0⟩⟩,⟨2,0,0,4⟩⟩
def leaf9 : Leaf :=
  ⟨⟨0,⟨0,0,0,0,0,0,4,4,0,0⟩⟩,⟨5,⟨0,0,3,0,0,0,0,0,0,0⟩⟩,⟨0,2,4,0⟩⟩
def leaf10 : Leaf :=
  ⟨⟨0,⟨0,0,0,0,0,0,4,4,0,0⟩⟩,⟨5,⟨0,3,0,0,0,0,0,0,0,0⟩⟩,⟨0,4,2,0⟩⟩
def leaf11 : Leaf :=
  ⟨⟨0,⟨0,0,0,0,0,0,4,4,0,0⟩⟩,⟨5,⟨3,0,0,0,0,0,0,0,0,0⟩⟩,⟨4,0,0,2⟩⟩

def leaves := [leaf0,leaf1,leaf2,leaf3,leaf4,leaf5,leaf6,leaf7,leaf8,leaf9,leaf10,leaf11]

def keep : Test := fun p q r => leaves.any (same ⟨p,q,r⟩)

theorem kept {r : End4} (h : keep p q r=true) : (⟨p,q,r⟩ : Leaf)∈leaves := by
  simpa [keep,List.any_eq_true,same_iff] using h

end Ternary.Canary
