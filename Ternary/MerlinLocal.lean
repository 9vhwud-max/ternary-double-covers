import Ternary.MerlinPivot

/-! Force two copies on both outer edges of the path at an off-anchor letter. -/
namespace Ternary.Merlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Ibis hiding degree
open Wagtail hiding ledger room
open Finch
open Spruce (Ten)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}

open Wren (room)

/-- On a section of the bridge table, let x,y,z be the three possible edges
01,03,34; the possible line entries are a,b,c on 1,3,4. -/
structure Local (a b c x y z : Nat) : Prop where
  odd : (a+b+c)%2=1
  left : 3≤room 0 0 a x+room 0 0 b y+room 0 0 c 0
  right : 3≤c+room 0 c a 0+room 0 c b z
  middle : 3≤b+room 0 b 0 y+room 0 b a 0+room 0 b c z
  noOne : b≠1

theorem local_of {A : List (Box 4)} (h : Double A)
    {i j l s : Fin 4} (f : Joint.Frame i s j l) (e : C A 0=0)
    (a : Xi A i=0) (b : Xij A i s=0) (c : Xij A s j=0) (d : Xij A j l=0) :
    Local (Xi A j) (Xi A l) (Xi A s) (Xij A i j) (Xij A i l) (Xij A l s) := by
  have t := Wren.low_parity h
  rw [← sum_Xi,four_sum f,e,a] at t
  have r := Wren.row_price h i
  have u := Wren.row_price h s
  have v := Wren.row_price h l
  rw [four_sum f] at r u v
  obtain ⟨hs,ij,il,sj,sl,jl,_⟩ := f
  simp only [Wren.tariff,hs,ij,il,sj,sl,hs.symm,il.symm,sl.symm,jl.symm,
    ite_true,ite_false,e,a,b,c,Xij_symm A l i,Xij_symm A l j,Xij_symm A s i,
    Xij_symm A s l,d] at r u v
  have z : room 0 (Xi A s) 0 0=0 := by simp [room]
  exact ⟨by omega,by omega,by omega,by omega,Xi_no_one h e l⟩

variable {a b c x y z : Nat}

theorem room_small (h : a≤4) (l : x≤2) : room 0 0 a x ≤ 2 := by
  unfold room; split <;> omega

theorem needs_two (h : b≤2) (u : 0<room 0 0 b y) : 2≤y ∧ (y=2 → 0<b) := by
  unfold room at u; split at u <;> omega

theorem outside (L : Local a b 0 x y z) (A : a≤4) (B : b≤2) (X : x≤2) :
    2≤y ∧ 2≤z ∧ (y=2 → b=2) := by
  have := room_small A X; have := room_small A (x:=0) (by decide)
  have e := L.left; have := L.right; have := L.noOne
  rw [show room 0 0 0 0=0 by decide] at e
  have := needs_two (y:=y) B (by omega)
  have := needs_two (y:=z) B (by omega)
  omega

theorem inside (L : Local a 0 3 x 0 z) (A : a≤4) : 3≤z := by
  have := L.odd
  have t : room 0 0 a 0=0 := by unfold room; split <;> omega
  have g := L.middle; rw [show room 0 0 0 0=0 by decide,t] at g
  unfold room at g; split at g <;> omega

end Ternary.Merlin
