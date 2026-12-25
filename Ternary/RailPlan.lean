import Ternary.RailAxes

/-! The two labelled rows; parity of rank four from the total volume. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {A : List (Box 6)} {i j k l r s : Fin 6}

/-- Two possible configurations of the first three ranks and
four distinct fivefold triples on the transversals. -/
structure Plan (A : List (Box 6)) (i j k l r s : Fin 6) : Prop
    extends Dipper.Layout A i j k l r s where
  double : Double A
  even4 : C A 4%2=0
  early : Early A
  soft : Soft A
  mode : (C A 0=0 ∧ Xi A s=3 ∧ Xij A r s=3) ∨ (C A 0=2 ∧ Xi A s=0 ∧ Xij A r s=4)
  bi : Xi A i=0
  bj : Xi A j=0
  bk : Xi A k=0
  bl : Xi A l=0
  br : Xi A r=0
  pij : Xij A i j=4
  pik : Xij A i k=0
  pil : Xij A i l=0
  pir : Xij A i r=0
  pis : Xij A i s=0
  pjk : Xij A j k=0
  pjl : Xij A j l=0
  pjr : Xij A j r=0
  pjs : Xij A j s=0
  pkl : Xij A k l=4
  pkr : Xij A k r=0
  pks : Xij A k s=0
  plr : Xij A l r=0
  pls : Xij A l s=0
  tijk : count A i j k=0
  tijl : count A i j l=0
  tijr : count A i j r=0
  tijs : count A i j s=0
  tikl : count A i k l=0
  tikr : count A i k r=5
  tiks : count A i k s=0
  tilr : count A i l r=0
  tils : count A i l s=5
  tirs : count A i r s=0
  tjkl : count A j k l=0
  tjkr : count A j k r=0
  tjks : count A j k s=5
  tjlr : count A j l r=5
  tjls : count A j l s=0
  tjrs : count A j r s=0
  tklr : count A k l r=0
  tkls : count A k l s=0
  tkrs : count A k r s=0
  tlrs : count A l r s=0
  fikr : FiveWay A (cube i k r) i k r
  fils : FiveWay A (cube i l s) i l s
  fjks : FiveWay A (cube j k s) j k s
  fjlr : FiveWay A (cube j l r) j l r

theorem count12 (A : List (Box 6)) (i j k : Fin 6) :
    count A i j k=count A j i k := by unfold count; rw [cube12]

theorem count23 (A : List (Box 6)) (i j k : Fin 6) :
    count A i j k=count A i k j := by unfold count; rw [cube23]

theorem even6 (h : Double A) (t : C A 3=20)
    (z : (C A 0=0 ∧ C A 1=3 ∧ C A 2=11) ∨ (C A 0=2 ∧ C A 1=0 ∧ C A 2=12)) :
    C A 4%2=0 := by
  have p := Hazel.mod32 h
  rcases z with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c,t] at p <;> omega

end Ternary.Rail
