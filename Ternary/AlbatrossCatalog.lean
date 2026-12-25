import Ternary.AlbatrossTable

/-! All sixty labelled minima in a point-free four-face, verified by reduction. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
def catalog : List Ten := [
  ⟨0,0,0,3,0,0,3,4,0,0⟩,
  ⟨0,0,0,3,0,3,0,4,0,0⟩,
  ⟨0,0,0,3,0,4,0,0,3,0⟩,
  ⟨0,0,0,3,0,4,0,3,0,0⟩,
  ⟨0,0,0,3,3,0,0,4,0,0⟩,
  ⟨0,0,0,3,3,4,0,0,0,0⟩,
  ⟨0,0,0,3,4,0,0,0,0,3⟩,
  ⟨0,0,0,3,4,0,0,3,0,0⟩,
  ⟨0,0,0,3,4,3,0,0,0,0⟩,
  ⟨0,0,3,0,0,0,3,0,4,0⟩,
  ⟨0,0,3,0,0,0,4,0,3,0⟩,
  ⟨0,0,3,0,0,0,4,3,0,0⟩,
  ⟨0,0,3,0,0,3,0,0,4,0⟩,
  ⟨0,0,3,0,3,0,0,0,4,0⟩,
  ⟨0,0,3,0,3,0,4,0,0,0⟩,
  ⟨0,0,3,0,4,0,0,0,0,3⟩,
  ⟨0,0,3,0,4,0,0,0,3,0⟩,
  ⟨0,0,3,0,4,0,3,0,0,0⟩,
  ⟨0,3,0,0,0,0,3,0,0,4⟩,
  ⟨0,3,0,0,0,0,4,0,0,3⟩,
  ⟨0,3,0,0,0,0,4,3,0,0⟩,
  ⟨0,3,0,0,0,3,0,0,0,4⟩,
  ⟨0,3,0,0,0,3,4,0,0,0⟩,
  ⟨0,3,0,0,0,4,0,0,0,3⟩,
  ⟨0,3,0,0,0,4,0,0,3,0⟩,
  ⟨0,3,0,0,0,4,3,0,0,0⟩,
  ⟨0,3,0,0,3,0,0,0,0,4⟩,
  ⟨3,0,0,0,0,0,0,0,3,4⟩,
  ⟨3,0,0,0,0,0,0,0,4,3⟩,
  ⟨3,0,0,0,0,0,0,3,0,4⟩,
  ⟨3,0,0,0,0,0,0,3,4,0⟩,
  ⟨3,0,0,0,0,0,0,4,0,3⟩,
  ⟨3,0,0,0,0,0,0,4,3,0⟩,
  ⟨3,0,0,0,0,0,3,4,0,0⟩,
  ⟨3,0,0,0,0,3,0,0,4,0⟩,
  ⟨3,0,0,0,3,0,0,0,0,4⟩,
  ⟨0,0,2,3,0,2,0,2,0,0⟩,
  ⟨0,0,2,3,4,0,0,0,0,0⟩,
  ⟨0,0,3,2,0,0,2,0,2,0⟩,
  ⟨0,0,3,2,4,0,0,0,0,0⟩,
  ⟨0,2,0,3,0,4,0,0,0,0⟩,
  ⟨0,2,0,3,2,0,0,2,0,0⟩,
  ⟨0,2,3,0,0,0,4,0,0,0⟩,
  ⟨0,2,3,0,2,0,0,0,2,0⟩,
  ⟨0,3,0,2,0,0,2,0,0,2⟩,
  ⟨0,3,0,2,0,4,0,0,0,0⟩,
  ⟨0,3,2,0,0,0,4,0,0,0⟩,
  ⟨0,3,2,0,0,2,0,0,0,2⟩,
  ⟨2,0,0,3,0,0,0,4,0,0⟩,
  ⟨2,0,0,3,2,2,0,0,0,0⟩,
  ⟨2,0,3,0,0,0,0,0,4,0⟩,
  ⟨2,0,3,0,2,0,2,0,0,0⟩,
  ⟨2,3,0,0,0,0,0,0,0,4⟩,
  ⟨2,3,0,0,0,2,2,0,0,0⟩,
  ⟨3,0,0,2,0,0,0,0,2,2⟩,
  ⟨3,0,0,2,0,0,0,4,0,0⟩,
  ⟨3,0,2,0,0,0,0,0,4,0⟩,
  ⟨3,0,2,0,0,0,0,2,0,2⟩,
  ⟨3,2,0,0,0,0,0,0,0,4⟩,
  ⟨3,2,0,0,0,0,0,2,2,0⟩]

def first (p : Ten) := catalog.any (identical p)

theorem first_iff (x : Ten) : first x=true ↔ x∈catalog := by
  simp [first,List.any_eq_true,identical_iff]

def classify (b c : Nat) :=
  Xylem.over b b b b b fun i j k l =>
  decide (i=1 ∨ j=1 ∨ k=1 ∨ l=1) ||
  Wren.upto (fun p =>
  Wren.upto (fun q =>
  Wren.upto (fun r =>
  Wren.upto (fun s =>
  Wren.upto (fun t =>
    let x : Ten := ⟨i,j,k,l,p,q,r,s,t,c-p-q-r-s-t⟩
    !fits x || !extra x || first x) (c-p-q-r-s)) (c-p-q-r)) (c-p-q)) (c-p)) c

set_option maxHeartbeats 44000000 in
theorem all_three : classify 3 7=true := by decide +kernel

set_option maxHeartbeats 44000000 in
theorem all_five : classify 5 4=true := by decide +kernel

theorem read {b c : Nat} (ok : classify b c=true) (x : Ten)
    (h : fits x=true) (z : extra x=true) (u : card1 x=b) (v : card2 x=c) :
    x∈catalog := by
  obtain ⟨i,j,k,l,p,q,r,s,t,w⟩ := x
  change i+j+k+l=b at u; change p+q+r+s+t+w=c at v
  have nz : ¬(i=1 ∨ j=1 ∨ k=1 ∨ l=1) := by
    have a := z
    simp only [extra,decide_eq_true_eq] at a
    obtain ⟨a,b,c,d,_⟩ := a
    exact fun e => e.elim a (fun e => e.elim b (fun e => e.elim c d))
  unfold classify at ok
  have s0 := Xylem.over_use ok u (by omega) (by omega) (by omega) (by omega)
  rw [decide_eq_false nz,Bool.false_or] at s0
  have y := Wren.upto_use (v:=p) s0 (by omega)
  have y := Wren.upto_use (v:=q) y (by omega)
  have y := Wren.upto_use (v:=r) y (by omega)
  have y := Wren.upto_use (v:=s) y (by omega)
  have y := Wren.upto_use (v:=t) y (by omega)
  rw [show c-p-q-r-s-t=w by omega] at y
  simpa only [h,z,Bool.not_true,Bool.false_or,first_iff] using y

theorem listed {A : List (Box 4)} {i j k l : Fin 4}
    (h : Double A) (a : C A 0=0) (fr : Joint.Frame i j k l)
    (v : price (label A i j k l)=46) : label A i j k l∈catalog := by
  have ⟨m,n⟩ := labelled A fr
  have r := (Yarrow.layers4 h).1
  have u := Avocet.seven (by decide) h a
  unfold price at v
  have e : (C A 1=3 ∧ C A 2=7) ∨ (C A 1=5 ∧ C A 2=4) := by omega
  rcases e with ⟨b,c⟩|⟨b,c⟩
  · exact read all_three _ (fit h a fr) (force h a fr) (m.trans b) (n.trans c)
  · exact read all_five _ (fit h a fr) (force h a fr) (m.trans b) (n.trans c)

end Ternary.Albatross
