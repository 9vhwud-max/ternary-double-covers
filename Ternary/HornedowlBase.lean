import Ternary.HornedowlPair

/-! Pricing individual row exceptions at the last projection. -/
namespace Ternary.Hornedowl
open Lower Chart
set_option maxHeartbeats 3530000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
/-- All unmarked rows not hit by J are deleted by D or listed in W. -/
def Blocked (A D : List (Box d)) (J : List (Fin d)) (W : List (Window d)) :=
  ∀ x, Active.count A x=0 → Active.count D x=0 →
    (∀ i∈J, ¬Pressure A i x) → x∈W

theorem base {b : Nat} (f : Floor d b) (p : FlareCut.Balanced A)
    (h : Blocked A D J W) :
    b≤A.length+2*D.length+2*W.length ∧ b≤A.length+2*D.length+W.length+1 := by
  obtain ⟨Q,g,l,w⟩ := pay_rows W
  have t : Meets A (D++Q) J := by
    intro x z y
    rw [Stilts.append] at y
    apply Classical.byContradiction
    intro b
    have u := w x (h x z (by omega) (fun i m a => b ⟨i,m,a⟩))
    omega
  have a := f _ (lit (twice p t))
  simp only [List.length_append] at a
  omega

noncomputable def rest (j : Fin (d+1)) (x : Window (d+1)) : Window d :=
  Classical.choose (peel x j)

theorem residual (j : Fin (d+1)) (x : Window (d+1)) :
    x=extendAt (rest j x) j (axis x j) := Classical.choose_spec (peel x j)

theorem cancel (x : Window d) : rest j (extendAt x j u)=x := by
  have y := residual j (extendAt x j u)
  rw [at_new] at y
  apply Weka.equality
  intro k
  have e := congrArg (fun z : Window (d+1) => axis z (old j k)) y
  simp only [old_window] at e
  exact e.symm

end Ternary.Hornedowl
