import Ternary.MalimbeJoint

/-! Choose the third letter and force a singleton there when the cut has order three. -/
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

theorem select_order (m : Fin 3 → Nat) :
    ∃ j v o, j≠v ∧ j≠o ∧ v≠o ∧ m j≤m v ∧ m v≤m o := by
  by_cases a : m 0≤m 1
  · by_cases b : m 1≤m 2
    · exact ⟨0,1,2,by decide,by decide,by decide,a,b⟩
    by_cases c : m 0≤m 2
    · exact ⟨0,2,1,by decide,by decide,by decide,c,by omega⟩
    exact ⟨2,0,1,by decide,by decide,by decide,by omega,a⟩
  by_cases b : m 0≤m 2
  · exact ⟨1,0,2,by decide,by decide,by decide,by omega,b⟩
  by_cases c : m 1≤m 2
  · exact ⟨1,2,0,by decide,by decide,by decide,c,by omega⟩
  exact ⟨2,1,0,by decide,by decide,by decide,by omega,by omega⟩

theorem reorder (i : j≠v) (u : j≠o) (e : v≠o) (G : List (Box (d+1))) :
    orders G none+orders G (some j)+orders G (some v)+orders G (some o)=2*G.length := by
  have t := twice_length G
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with x|x|x <;>
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with y|y|y <;>
    rcases (show o=0 ∨ o=1 ∨ o=2 by omega) with z|z|z <;>
    subst j <;> subst v <;> subst o <;> omega

theorem star_seen (h : CometCore.Twice G) (z : Solid G) (q : orders G (some j)=3) :
    0<orders (group G (some j)) none := by
  have f := tails h (some j)
  have g : Solid (group G (some j)) := z.select _
  have t : ∀ b∈group G (some j), port b.1 (some j)=true := fun _ i => (List.mem_filter.mp i).2
  unfold orders at q
  generalize group G (some j)=R at *
  match R with
  | [(s,a),(t',b),(u,c)] =>
    have w := t (s,a) (.head _)
    have y := t (t',b) (.tail _ (.head _))
    have m := t (u,c) (.tail _ (.tail _ (.head _)))
    obtain ⟨i,k,l⟩ := three_heads g f
    rcases through s t' u (some j) none w y m i k l with p|p|p
    · exact reaches s (.head _) p
    · exact reaches t' (.tail _ (.head _)) p
    exact reaches u (.tail _ (.tail _ (.head _))) p
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at q

end Ternary.Spurfowl
