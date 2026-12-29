import Ternary.GumleafEntry

/-! A fixed strict incoming pair robust to deletions certified jointly with its pivot. -/
namespace Ternary.Gumleaf
open Lower Chart
set_option maxHeartbeats 3650000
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
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird Meadowlark
open Rosyfinch
variable {m w s : Nat}
open Bristlebird
variable {E H : Fin d → Fin d → Prop}
open Cardinal
variable {n a t v : Nat} {P L₁ : Window d → Prop} {F : Fin d → Window d → Prop}
/-- A strict fan excludes all destinations which are themselves under pressure. -/
def Fan (A : List (Box d)) (F : Fin d → Window d → Prop)
    (i j : Fin d) (x : Window d) :=
  F i x ∧ axis x j=none ∧ ¬Pressure A j x

/-- A fixed ordered pair, before any deletions. -/
def Hard (A : List (Box d)) (F : Fin d → Window d → Prop)
    (q w : Nat) (i j : Fin d) := ¬Erasable (Fan A F i j) q w

theorem spoke (c : ChoiceRows A F) {j : Fin d} (h : Hard A F q w i j) :
    Spoke A i j := by
  obtain ⟨x,z,y,g⟩ := occurs h
  have b := c.valid _ _ z
  exact ⟨fun e => g (e.symm ▸ b),x,b,y⟩

theorem choose_head (h : ¬Erasable (Entry A F J i) (J.length*q) (J.length*w)) :
    ∃ j∈J, Hard A F q w i j := by
  apply Classical.byContradiction
  intro u
  have y (j) (s : j∈J) : Erasable (Fan A F i j) q w :=
    Classical.byContradiction fun a => u ⟨j,s,a⟩
  apply h
  refine reduce (gather J y) ?_ (Nat.le_refl _) (Nat.le_refl _)
  rintro x ⟨f,⟨j,z,r⟩,o⟩
  exact ⟨j,z,f,r,o j z⟩

theorem robust (p : Double A) (c : ChoiceRows A F) (h : J.Nodup)
    (l : 1≤J.length) (b : J.length≤8) (u : J.length*q≤t) (z : J.length*w≤v)
    (g : Room d J.length A.length ((d-J.length)*t) ((d-J.length)*v)) :
    ∃ i, i∉J ∧ ¬Erasable (Entry A F J i) t v ∧ ¬Erasable (F i) t v ∧
      ∃ j∈J, Hard A F q w i j := by
  obtain ⟨i,y,r⟩ := bridge p c h l b g
  refine ⟨i,y,r,fun f => r (reduce f (fun _ a => a.1) (Nat.le_refl _) (Nat.le_refl _)),?_⟩
  exact choose_head (fun a => r (reduce a (fun _ x => x) u z))

end Ternary.Gumleaf
