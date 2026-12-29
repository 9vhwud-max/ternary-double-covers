import Ternary.RedwingWeights

/-! The only possible column weights at order seven are zero, thirty and thirty-two. -/
namespace Ternary.Redwing
open Lower Chart
set_option maxHeartbeats 4960000
set_option maxRecDepth 4966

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
open Helmetshrike Saltator Redhead Turnstone Weka
open Cisticola Forktail Stoneturner Frogmouth
open Active.Refine SupportCode Beacon Scaup
open Active.Refine.Foot.Offset.Carrier
open Mangotree Coppersmith Crestedlark
open Bronzemannikin
open Eremomela

theorem census_seven {a b c : Nat} (i : a=0 ∨ 4≤a) (j : b=0 ∨ 4≤b) (k : c=0 ∨ 4≤c)
    (l : a≤7) (m : b≤7) (n : c≤7) (e : a+b+c=14) :
    give 7 a+give 7 b+give 7 c=0 ∨
    give 7 a+give 7 b+give 7 c=30 ∨
    give 7 a+give 7 b+give 7 c=32 := by
  have f (x : Nat) (q : x=0 ∨ 4≤x) (r : x≤7) : x=0 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 := by omega
  rcases f a i l with x|x|x|x|x <;> rcases f b j m with y|y|y|y|y <;>
    subst a <;> subst b <;> try omega
  all_goals
    have t (p q : Nat) (g : p+q+c=14) : c=14-(p+q) := by omega
    rw [t _ _ e]
    decide

theorem at_first (h : CometCore.Twice G) (z : Solid G) (r : G.length=7)
    (e : orders G none=0) :
    columnSum G 0=0 ∨ columnSum G 0=30 ∨ columnSum G 0=32 := by
  have u (v) : orders G (some v)=0 ∨ 4≤orders G (some v) := by
    have t := minimum h z (some v)
    have y : orders G (some v)≠3 := fun x => Nat.ne_of_gt (force_all h z x none) e
    omega
  have b (v) : orders G (some v)≤7 := by
    rw [←r]
    exact List.length_filter_le _ _
  have := twice_length G
  rw [column_count e,r]
  exact census_seven (u 0) (u 1) (u 2) (b 0) (b 1) (b 2) (by omega)

theorem all_columns (h : CometCore.Twice A) (z : Solid A) (e : A.length=7)
    (u : Elm.Pure A) (i : Fin d) :
    columnSum A i=0 ∨ columnSum A i=30 ∨ columnSum A i=32 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    have v : orders (A.map (raiseAt i)) none=0 := by
      apply List.length_eq_zero_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b w
      obtain ⟨x,y⟩ := List.mem_filter.mp w
      obtain ⟨c,k,rfl⟩ := List.mem_map.mp x
      have a := Roughleg.in_pairs (u c k) i
      change port (axis c i) none=true at y
      cases t : axis c i <;> rw [t] at a y <;> contradiction
    rw [←shift_front]
    exact at_first (raise_twice h i) ((raise_pull A i).solid z) (by rw [List.length_map,e]) v

end Ternary.Redwing
