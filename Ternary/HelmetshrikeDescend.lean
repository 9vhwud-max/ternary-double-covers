import Ternary.HelmetshrikeFill

/-! A counterexample of order seven would persist with no singleton sides. -/
namespace Ternary.Helmetshrike
open Lower Chart
set_option maxHeartbeats 4930000
set_option maxRecDepth 4936

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun
open Yellowfront
open Oriolefinch
open Woodshrike
variable {j o : Fin 3} {N : List (Box d)}
open Malimbe
variable {D : Nat} {F : Box d → Box D}
open Brushfinch

theorem unpaid (h : CometCore.Twice G) (z : Solid G) (r : G.length=7)
    (w : ¬Pay G 7) (u : 0<orders G none) :
    ∃ j, orders G (some j)=0 ∧ CometCore.Twice (projected G none) := by
  by_cases m : Fixed G
  · exact fixed_star h u m
  obtain ⟨j,t,p⟩ := Spurfowl.remaining h z r m u w
  exact ⟨j,t,Oriolefinch.star_twice h z p⟩

theorem to_pairs (h : CometCore.Twice G) (z : Solid G) (r : G.length=7)
    (w : ¬Pay G 7) : ∃ H : List (Box (d+1)), CometCore.Twice H ∧ Solid H ∧
      H.length=7 ∧ ¬Pay H 7 ∧ Elm.Pure H := by
  generalize t : total G thin=m
  induction m using Nat.strongRecOn generalizing G with
  | ind m ih =>
    by_cases v : Elm.Pure G
    · exact ⟨G,h,z,r,w,v⟩
    obtain ⟨i,g⟩ := find_slot v
    have s := raise_twice h i
    have y := raise_pull G i
    have e := y.solid z
    have a : (G.map (raiseAt i)).length=7 := by rw [List.length_map,r]
    have b : ¬Pay (G.map (raiseAt i)) 7 := fun f => w (y.pay f)
    obtain ⟨j,q,p⟩ := unpaid s e a b g
    have f := fill_pull q
    have c := cost_fill (G.map (raiseAt i)) j
    rw [cost_raise] at c
    exact ih (total ((G.map (raiseAt i)).map (fill j)) thin) (by omega)
      (fill_twice s q p) (f.solid e) (by rw [List.length_map,a]) (fun o => b (f.pay o)) rfl

end Ternary.Helmetshrike
