import Ternary.WhistlerPivot

/-! Choose the head before the two erasing lists. -/
namespace Ternary.Whistler
open Lower Chart
set_option maxHeartbeats 3680000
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
open Gumleaf
variable {S T : Window d → Prop} {R : Window (d+1) → Prop}
open Longspur
open Bluefinch
theorem head (u : J.length*t≤s) (a : ¬Bought b c s (Entry A F J i)) :
    ∃ j∈J, ¬Bought b c t (Fan A F i j) := by
  apply Classical.byContradiction
  intro y
  have v (j) (m : j∈J) : Bought b c t (Fan A F i j) :=
    Classical.byContradiction fun x => y ⟨j,m,x⟩
  apply a
  refine raise (Whistler.gather J v) ?_ u
  rintro x ⟨f,⟨j,z,r⟩,o⟩
  exact ⟨j,z,f,r,o j z⟩

theorem paired (p : Double A) (f : ChoiceRows A F) (h : J.Nodup)
    (l : 1≤J.length) (v : J.length≤8) (u : J.length*t≤s)
    (g : Toll d J.length A.length c ((d-J.length)*s)) :
    ∃ i, i∉J ∧ ¬Bought (2^(d-J.length)) c s (Entry A F J i) ∧
      ¬Bought (2^(d-J.length)) c s (F i) ∧
      ∃ j∈J, ¬Bought (2^(d-J.length)) c t (Fan A F i j) := by
  obtain ⟨i,y,a⟩ := pivot p f h l v g
  refine ⟨i,y,a,?_,head u a⟩
  exact fun z => a (raise z (fun _ r => r.1) (Nat.le_refl _))

end Ternary.Whistler
