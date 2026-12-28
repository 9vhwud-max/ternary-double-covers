import Ternary.BustardSharp

/-! Normalize the price and treat a mask as a duplicate pair. -/
namespace Ternary.Bowerbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}

structure Regular (V : List (List (Box d))) : Prop where
  physical : Mixed V.flatten []
  solid : Solid V
  panel : ∀ C∈V, Panel C

theorem twice (h : Regular V) (m : A∈V) : Twice A :=
  all_twice h.physical h.solid m

def fee (C : List (Box d)) := C.length-Greylag.live C
def wallet (V : List (List (Box d))) := total V fee

theorem spent (V : List (List (Box d))) :
    wallet V+groups V=V.flatten.length := by
  unfold wallet groups;rw [←total_plus,flatten_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro C _
  unfold fee Greylag.live;split <;> omega

theorem actual_cost (h : Regular V) : Railbird.base V bit=wallet V := by
  unfold Railbird.base wallet
  apply congrArg List.sum
  apply List.map_congr_left
  intro C m
  have := exact_save (h.panel C m) (twice h m)
  unfold fee;omega

def clones (M : List (Box d)) := M.map (fun b => [b,b])
def pack (V : List (List (Box d))) (M : List (Box d)) := V++clones M

theorem clone_tally (M : List (Box d)) (x) :
    tally (clones M).flatten x=2*tally M x := by
  induction M with
  | nil => rfl
  | cons b M ih =>
    have e : (clones (b::M)).flatten=b::b::(clones M).flatten := rfl
    rw [e];unfold tally at *
    simp only [List.map_cons,List.sum_cons,ih];omega

theorem packed_price (V : List (List (Box d))) (M : List (Box d)) :
    wallet (pack V M)+groups V=V.flatten.length+M.length := by
  have q : wallet (clones M)=M.length := by
    induction M with
    | nil => rfl
    | cons c M ih =>
      change 1+wallet (clones M)=(c::M).length
      rw [ih,List.length_cons,Nat.add_comm]
  have g : wallet (pack V M)=wallet V+wallet (clones M) := by
    simp [pack,wallet,total]
  rw [g,q];have := spent V;omega

end Ternary.Bowerbird
