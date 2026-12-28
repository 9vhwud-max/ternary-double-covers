import Ternary.RockjumperScar

/-! Exact source-line mass from the surviving suffixes. -/
namespace Ternary.Rockjumper
open Lower Chart
set_option maxHeartbeats 2640000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
open Shoveler
variable {r : Nat} {u : Cut} {C Q : List (Box (d+3))}
def row (B : List (Box (d+2))) (y : Cut) (w : Window d) (u : Cut) :=
  hits B (y,u,w)

def units (B : List (Box (d+2))) (y : Cut) (w : Window d) :=
  hits (skip B) (y,w)

def colour (B : List (Box (d+2))) (y : Cut) (w : Window d) (i : Fin 3) :=
  total B fun b => if b.2.1=.omitOne i then mark (d:=d+1) (y,w) (Shoveler.tail b) else 0

theorem row_add (b : Box (d+2)) (B : List (Box (d+2))) (y : Cut) (w : Window d)
    (u : Cut) : row (b::B) y w u =
    shows u b.2.1 * mark (d:=d+1) (y,w) (Shoveler.tail b) + row B y w u := by
  unfold row
  rw [←(exchange (b::B) u y w).2,←(exchange B u y w).2]
  erw [hits_crop, hits_crop (turn B)]
  change hits (branch u (b::B)) _=_
  rw [head_cut]
  split
  · next r => unfold hits;rw [total_cons,r,Nat.one_mul];rfl
  · next r =>
    have z : shows u b.2.1=0 := by unfold shows at r ⊢;omega
    rw [z,Nat.zero_mul,Nat.zero_add]
    rfl

theorem units_add (b : Box (d+2)) (B : List (Box (d+2))) (y : Cut) (w : Window d) :
    units (b::B) y w = mark (d:=d+1) (y,w) (Shoveler.tail b) + units B y w :=
  total_cons _ _ _

theorem mass (B : List (Box (d+2))) (y : Cut) (w : Window d) :
    Greylag.four (row B y w)=2*units B y w := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have q := Greylag.faces b.2.1
    simp only [Greylag.four,row_add,units_add] at q ih ⊢
    have l := congrArg (fun n => n*mark (d:=d+1) (y,w) (Shoveler.tail b)) q
    simp only [Nat.add_mul] at l
    omega

end Ternary.Rockjumper
