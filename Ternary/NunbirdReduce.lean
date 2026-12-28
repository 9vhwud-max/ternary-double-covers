import Ternary.NunbirdSeparate

/-! At seven units only low bits and individual masks are needed. -/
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

theorem plus_atoms {B : List (Box 3)} (h : ∀ C∈V, Panel C) :
    ∀ C∈V++Nene.atoms B, Panel C := by
  intro C m
  rcases List.mem_append.mp m with u|u
  · exact h _ u
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp u
  exact Nene.atom_panel b

theorem low_append (V : List (List (Box 3))) (B : List (Box 3)) (w) :
    lows (V++Nene.atoms B) w=lows V w+total B (mark w) := by
  rw [←Nene.marked_atoms]
  simp only [lows,total,List.map_append,List.sum_append]

variable {W : List (List (Box 3))}

/-- No assumptions about mutual compatibility of the high bits. -/
theorem reduction (h : Legal V) (g : ∀ C∈W, Panel C)
    (t : ∀ w, 1≤highs V w+lows W w)
    (n : Railbird.base V bit+W.length≤7) :
    (∀ C∈V, ¬Broad C) ∧
    ∃ B : List (Box 3), B.length≤Railbird.base V bit ∧
      Filled (W++Nene.atoms B) ∧ W.length+B.length≤7 := by
  obtain ⟨H,B,p,e,r,q⟩ := broad_split h
  have u (w) : 1≤highs H w+lows (W++Nene.atoms B) w := by
    rw [low_append];have := t w;have := q w;omega
  have f := plus_atoms (B:=B) g
  have b := broad_price p f u
  have y : (W++Nene.atoms B).length=W.length+B.length := by simp [Nene.atoms]
  rw [y] at b
  have a : H=[] := Classical.byContradiction (fun i => by have := b.2 i;omega)
  subst H
  refine ⟨fun C m k => List.not_mem_nil (e C m k),B,by omega,⟨f,?_⟩,by omega⟩
  intro w
  have l : 1≤0+lows (W++Nene.atoms B) w := u w
  rw [Nat.zero_add] at l
  exact l

end Ternary.Nunbird
