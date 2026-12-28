import Ternary.BowerbirdContact

/-! Count actual occurrences, even in a list with repeated values. -/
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

theorem lit (m : a∈A) (p : Panel A) (t : Twice A) {x : Point d}
    (y : hit a x=1) : bit A (Nene.here x)=1 := by
  have v : vol (Nene.here x) a=hit a x := by
    simpa only [total,tally,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      using Nene.trace_point [a] x
  exact panel_mark p t m (by rw [mark,v,y])

theorem no_contact (h : Regular V) (m : A∈V) (n : B∈V)
    (g : Near A x) (f : Near B x) (k : Joint A B x) : A=B := by
  apply Classical.byContradiction;intro r
  obtain ⟨y,a,i,b,j,u,v⟩ := contact (h.panel A m) (h.panel B n) (twice h m) (twice h n) g f k
  have w := Fruitcrow.twice_total (fun C => bit C (Nene.here y)) m n r
  rw [lit i (h.panel A m) (twice h m) u,lit j (h.panel B n) (twice h n) v] at w
  have := (actual h.physical h.solid h.panel).1.2 y
  omega

theorem unique (h : Regular V) (m : A∈V) (g : Near A x) (k : ∀ C∈V, Near C x → Joint A C x)
    (p : ∀ C∈V, Fan C x → Near C x) (y : Fin d) : reach V x y≤1 := by
  obtain ⟨z,a,i,_,_,u,_⟩ :=
    contact (h.panel A m) (h.panel A m) (twice h m) (twice h m) g g (k _ m g)
  have l := lit i (h.panel A m) (twice h m) u
  refine Nat.le_trans ?_ ((actual h.physical h.solid h.panel).1.2 z)
  apply total_le
  intro C n
  rw [ray];split
  next t =>
    have f := p C n t.1
    rw [←no_contact h m n g f (k C n f),l]
    decide
  exact Nat.zero_le _

end Ternary.Bowerbird
