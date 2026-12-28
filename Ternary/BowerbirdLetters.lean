import Ternary.BowerbirdRotate

/-! Every letter branch is a new physical model. -/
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

def sectionAt (G : List (List (Box (d+1)))) (v : Fin 3) :=
  G.map (crop (some v))

theorem piece (L : List (Box (d+1))) (v : Fin 3) (x : Point d) :
    tally (crop (some v) L) x=tally L (v,x) := by
  exact (Nene.trace_point _ _).symm.trans
    ((letter_sum L v (Nene.here x)).symm.trans (Nene.trace_point L (v,x)))

theorem section_hit (G : List (List (Box (d+1)))) (v : Fin 3) (x : Point d) :
    tally (sectionAt G v).flatten x=tally G.flatten (v,x) := by
  induction G with
  | nil => rfl
  | cons C G ih =>
    have q : sectionAt (C::G) v=crop (some v) C::sectionAt G v := rfl
    rw [q,List.flatten_cons,List.flatten_cons]
    have l := piece C v x
    simp only [tally,List.map_append,List.sum_append] at ih l ⊢
    omega

theorem letter (h : Regular G) (v : Fin 3) : Regular (sectionAt G v) := by
  constructor
  · intro x
    rw [section_hit]
    exact h.physical (v,x)
  · intro C m
    obtain ⟨D,l,rfl⟩ := List.mem_map.mp m
    exact even (project_twice (twice h l) v)
  intro C m
  obtain ⟨D,l,rfl⟩ := List.mem_map.mp m
  exact panel_sub (h.panel D l) (crop_row _ _)

theorem read_letter (h : Regular G) (v : Fin 3) :
    Railbird.base G (lower bit (some v))=wallet (sectionAt G v) := by
  rw [←actual_cost (letter h v)]
  have y (C : List (Box (d+1))) : lower bit (some v) C=bit (crop (some v) C) :=
    fixed C high v
  simp only [Railbird.base,total,sectionAt,List.map_map,Function.comp_def,y]

end Ternary.Bowerbird
