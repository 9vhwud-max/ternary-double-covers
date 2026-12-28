import Ternary.BabblerOrigin

/-! At price seven the nonlinear rows survive mask replacement. -/
namespace Ternary.Babbler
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
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}
open Nighthawk Fruitcrow
variable {u : α → Signal 3} {B : List (Box 3)} {r : Pattern 3}

variable {W H : List (List (Box 3))}
theorem recode (h : Legal H) (g : ∀ C∈W, Panel C)
    (t : ∀ w, 1≤highs H w+lows W w+total B (mark w))
    (k : Railbird.base H bit+Railbird.base W firstBit+B.length≤7) :
    ∃ T : List (Box 3), Filled (Nene.paid W++Nene.atoms T) ∧
    (Nene.paid W++Nene.atoms T).length≤7 := by
  have m (C) (a : C∈Nene.paid W) := g _ (List.mem_filter.mp a).1
  have p := plus_atoms (B:=B) m
  have y (w) : 1≤highs H w+lows (Nene.paid W++Nene.atoms B) w := by
    rw [low_append,←Nat.add_assoc]
    have u : lows (Nene.paid W) w=lows W w := Nene.same_signals W w
    rw [u];exact t w
  have n := Nene.paid_cost W
  have a : (Nene.paid W++Nene.atoms B).length=(Nene.paid W).length+B.length :=
    by simp [Nene.atoms]
  obtain ⟨_,D,r,u,l⟩ := reduction h p y (by omega)
  have z : Filled (Nene.paid W++Nene.atoms (B++D)) := by
    simpa only [Nene.atoms,List.map_append,List.append_assoc] using u
  refine ⟨B++D,z,?_⟩
  simp only [Nene.atoms,List.length_append,List.length_map]
  rw [a] at l
  omega

end Ternary.Babbler
