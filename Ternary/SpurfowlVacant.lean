import Ternary.SpurfowlOccupied

/-! Any unpaid nonconstant column containing singletons is missing a letter and has a small star. -/
namespace Ternary.Spurfowl
open Lower Chart
set_option maxHeartbeats 4910000
set_option maxRecDepth 4916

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

theorem vacant (h : CometCore.Twice G) (z : Solid G) (r : G.length=7)
    (i : j≠v) (u : j≠o) (e : v≠o) (t : orders G (some j)=0)
    (n : orders G (some v)≤orders G (some o))
    (m : ¬Fixed G) (k : 5≤orders G none) : Pay G 7 := by
  have f (j' : Fin 3) (g : j≠j') : 4≤orders G (some j') := by
    have a : orders G (some j')≠0 :=
      fun x => m (fixed_of_two (by omega) (by simp [g]) t x)
    have b : orders G (some j')≠3 :=
      fun x => Nat.ne_of_gt (force_all h z x (some j)) t
    have := minimum h z (some j')
    omega
  have b : orders (group G (some j)) none=0 := by
    have y : group G (some j)=[] := List.eq_nil_of_length_eq_zero t
    rw [y];rfl
  have := f v i
  have := reorder i u e G
  have := common_size G j
  have := section_size G i
  have := section_size G u
  apply sorted_pay h i u e (by omega) (by omega)
  rw [t]
  exact charge_empty (by omega) (by omega) (by omega) (by omega) (by omega)

theorem remaining (h : CometCore.Twice G) (z : Solid G) (r : G.length=7)
    (m : ¬Fixed G) (k : 0<orders G none) (w : ¬Pay G 7) :
    ∃ j, orders G (some j)=0 ∧ orders G none≤4 := by
  obtain ⟨j,v,o,i,u,e,g,n⟩ := select_order (fun a => orders G (some a))
  have t : orders G (some j)=0 := by
    by_cases t : 0<orders G (some j)
    · exact False.elim (w (all_letters h z r i u e g n t k))
    omega
  have q : ¬5≤orders G none := fun x => w (vacant h z r i u e t n m x)
  exact ⟨j,t,by omega⟩

end Ternary.Spurfowl
