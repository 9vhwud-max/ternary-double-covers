import Ternary.RoughlegSlices

/-! Whenever the exceptions differ, some axis has exceptions in all three children. -/
namespace Ternary.Roughleg
open Lower Chart
set_option maxHeartbeats 4720000
set_option maxRecDepth 4726

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
open Waterpipit
open Beecreeper
open Treefinch
open Honeyguide
open Sunangel
open Wryneck
open Orangechat
variable {i : Fin (d+1)} {v : Fin 3}
def Flat (L : List (Box d)) := ∀ a∈L, ∀ b∈L, a=b

theorem coordinate {x y : Box d} (w : ∀ i, axis x i=axis y i) : x=y := by
  induction d with
  | zero => cases x;cases y;rfl
  | succ d ih =>
    obtain ⟨s,x⟩ := x
    obtain ⟨t,y⟩ := y
    have z : s=t := w 0
    have v : x=y := ih (fun i => w i.succ)
    rw [z,v]

theorem same_omit (s t : Side) (v : Fin 3) (u : isPair s=1) (w : isPair t=1)
    (a : s.hit v=0) (b : t.hit v=0) : s=t := by
  cases s <;> cases t <;> rename_i i j <;> revert i j v <;> decide +kernel

theorem spreading {L : List (Box (d+1))} (u : Elm.Pure L) (n : ¬Flat L) :
    ∃ i : Fin (d+1), ∀ v, 0<part L i v := by
  apply Classical.byContradiction
  intro g
  apply n
  intro a v b w
  apply coordinate
  intro i
  have x : ∃ j, part L i j=0 := by
    apply Classical.byContradiction
    intro r
    exact g ⟨i,fun j => Nat.pos_of_ne_zero (fun s => r ⟨j,s⟩)⟩
  obtain ⟨j,t⟩ := x
  rw [length_total] at t
  have p := member (fun z => (axis z i).hit j) v
  have q := member (fun z => (axis z i).hit j) w
  exact same_omit _ _ j (in_pairs (u _ v) i) (in_pairs (u _ w) i) (by omega) (by omega)

end Ternary.Roughleg
