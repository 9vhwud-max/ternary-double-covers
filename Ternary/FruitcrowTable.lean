import Ternary.FruitcrowAxes

/-! Full row and column margins on a saturated plane. -/
namespace Ternary.Fruitcrow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}

abbrev Table := Fin 3 → Fin 3 → Nat
def rSum (f : Table) (i : Fin 3) := f i 0+f i 1+f i 2
def cSum (f : Table) (j : Fin 3) := f 0 j+f 1 j+f 2 j

structure Six (f : Table) : Prop where
  rows : ∀ i, rSum f i=2
  cols : ∀ j, cSum f j=2

theorem saturate {f : Table} (e : rSum f 0+rSum f 1+rSum f 2=6)
    (g : ∀ i, rSum f i≤2) (a : ∀ j, cSum f j≤2) : Six f := by
  have q := g 0;have t := g 1;have v := g 2
  have x := a 0;have y := a 1;have z := a 2
  have u : cSum f 0+cSum f 1+cSum f 2=6 := by unfold cSum;unfold rSum at e;omega
  constructor <;> intro i <;>
    rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl <;> omega

def read3 (P : List (Box 3)) (x y z : Cut) := firstBit P (x,y,z,())

theorem first_bound (g : DoubleSide P) (x y : Cut) :
    read3 P (some 0) x y+read3 P (some 1) x y+read3 P (some 2) x y≤2 :=
  parallel g (x,y,())

theorem mid_bound (g : DoubleSide (Row P)) (x y : Cut) :
    read3 P x (some 0) y+read3 P x (some 1) y+read3 P x (some 2) y≤2 := by
  have k (a) : read3 P x (some a) y=firstBit (crop x P) (some a,y,()) :=
    on_cut P x _
  rw [k,k,k]
  exact parallel (row_pair g _) _

theorem last_bound (g : DoubleSide (Row (Row P))) (x y : Cut) :
    read3 P x y (some 0)+read3 P x y (some 1)+read3 P x y (some 2)≤2 := by
  have p : DoubleSide (Row (crop x P)) := fun b m => g b (tail_subset _ m)
  have k (a) : read3 P x y (some a)=firstBit (crop y (crop x P)) (some a,()) :=
    (on_cut P x _).trans (on_cut _ y _)
  rw [k,k,k]
  exact parallel (row_pair p _) _

end Ternary.Fruitcrow
