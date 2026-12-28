import Ternary.NunbirdEight

/-! The full three-coordinate threshold with arbitrary masks and both types of signals. -/
namespace Ternary.Nunbird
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
open Fruitcrow
variable {s : Pattern d}

variable {W : List (List (Box 3))} {B : List (Box 3)}

/-- Masks may overlap the projected supports as well. Only the low
panels are required to have mutually disjoint point supports. -/
theorem price (h : Legal V) (g : ∀ C∈W, Panel C)
    (t : ∀ w, 1≤highs V w+lows W w+total B (mark w))
    (e : ∀ a b c, total W (fun C => surface C a b c)≤1) :
    8≤Railbird.base V bit+Railbird.base W firstBit+B.length := by
  have m (C) (a : C∈Nene.paid W) := g _ (List.mem_filter.mp a).1
  have p := plus_atoms (B:=B) m
  have y (w) : 1≤highs V w+lows (Nene.paid W++Nene.atoms B) w := by
    rw [low_append,←Nat.add_assoc]
    have u : lows (Nene.paid W) w=lows W w := Nene.same_signals W w
    rw [u];exact t w
  apply Nat.le_of_not_gt;intro k
  have n := Nene.paid_cost W
  have a : (Nene.paid W++Nene.atoms B).length=(Nene.paid W).length+B.length :=
    by simp [Nene.atoms]
  obtain ⟨_,D,r,u,l⟩ := reduction h p y (by omega)
  have z : Filled (Nene.paid W++Nene.atoms (B++D)) := by
    simpa only [Nene.atoms,List.map_append,List.append_assoc] using u
  have x (a b c) : total (Nene.paid W) (fun C => surface C a b c)≤1 :=
    Nat.le_trans (Nat.le_of_eq (Nene.same_signals W (some a,some b,some c,()))) (e a b c)
  have w := Nene.eight z x
  rw [List.length_append] at w
  omega

theorem low_floor (h : Legal V) (g : ∀ C∈W, Panel C)
    (t : ∀ w, 1≤highs V w+lows W w+total B (mark w)) :
    7≤Railbird.base V bit+Railbird.base W firstBit+B.length := by
  have m (C) (a : C∈Nene.paid W) := g _ (List.mem_filter.mp a).1
  have p := plus_atoms (B:=B) m
  have y (w) : 1≤highs V w+lows (Nene.paid W++Nene.atoms B) w := by
    rw [low_append,←Nat.add_assoc]
    have u : lows (Nene.paid W) w=lows W w := Nene.same_signals W w
    rw [u];exact t w
  have r := seven_needed h p y
  have n := Nene.paid_cost W
  simp only [Nene.atoms,List.length_append,List.length_map] at r
  omega

end Ternary.Nunbird
