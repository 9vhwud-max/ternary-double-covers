import Ternary.StorkNine

/-! Three finite regimes allowing nine pivots. -/
namespace Ternary.Stork
open Lower Chart
set_option maxHeartbeats 3580000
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
open Mistletoebird
variable {R : Nat → Nat → Prop} {Z : List (Window d)}
open Flyeater
variable {q₀ w₀ w s m a : Nat}
open Thrush
variable {n t : Nat}
open Whiteeye
variable {g : Nat}
theorem eight_lit : Floor 8 247 := fun _ => Goosander.eight

theorem eight_exact : ExactFloor 8 277 := fun _ => Darter.size8

theorem tens (p : Double A) (t : A.length≤2^d) (y : d=10)
    (z : R 0 0) (u : ∀ q w, R q w → Thrush.bill 2 1 D.length W.length q w<119) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=9 ∧ Stair A D W R J :=
  nine (k:=2) (g:=119) (e:=31) p t y (by decide) (paired eight_lit) eight_exact
    (by decide) (by decide +kernel) (by decide +kernel) z u

theorem elevens (p : Double A) (t : A.length≤2^d) (y : d=11)
    (z : R 0 0) (u : ∀ q w, R q w → Thrush.bill 3 1 D.length W.length q w<197) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=9 ∧ Stair A D W R J :=
  nine (k:=3) (g:=197) (e:=31) p t y (by decide) (paired eight_lit) eight_exact
    (by decide) (by decide +kernel) (by decide +kernel) z u

theorem twelves (p : Double A) (t : A.length≤2^d) (y : d=12)
    (z : R 0 0) (u : ∀ q w, R q w → Thrush.bill 4 2 D.length W.length q w<126) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=9 ∧ Stair A D W R J :=
  nine (k:=4) (g:=126) (e:=30) p t y (by decide) (single eight_lit) eight_exact
    (by decide) (by decide +kernel) (by decide +kernel) z u

end Ternary.Stork
