import Ternary.RavenDistance

/-! At order six the partner removes at least two ordered arcs in rank four. -/
namespace Ternary.Raven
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

theorem reach_six (p : Panel (a::A)) (t : Twice (a::A)) (n : (a::A).length=6) :
    ∃ c : Nat, pairs a≤c+2 ∧
      arcs (a::A)+c*c+pairs a ≤ pairs a*pairs a+c := by
  obtain ⟨b,m,k⟩ := close_partner p t (by omega)
  have u := omit_coincide p n m
  have e := sq (coincide a b) (fun i => Nat.le_trans (coincide_le a b i) (slots_le a i))
  have r := slot_sq a
  exact ⟨sumI (coincide a b),k,by omega⟩

theorem four_six (p : Panel (a::A)) (t : Twice (a::A))
    (n : (a::A).length=6) (r : pairs a=4) : arcs (a::A)≤10 := by
  obtain ⟨c,v,e⟩ := reach_six p t n
  have h := Nat.mul_le_mul_right c (show 2≤c by omega)
  rw [r] at e;omega

theorem five_six (p : Panel (a::A)) (t : Twice (a::A))
    (n : (a::A).length=6) (r : pairs a=5) : arcs (a::A)≤14 := by
  obtain ⟨c,v,e⟩ := reach_six p t n
  have h := Nat.mul_le_mul_right c (show 3≤c by omega)
  rw [r] at e;omega

end Ternary.Raven
