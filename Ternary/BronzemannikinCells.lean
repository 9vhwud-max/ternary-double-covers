import Ternary.BronzemannikinUnits

/-! At degree six and minimum depth two the sum of depths is sixteen or seventeen. -/
namespace Ternary.Bronzemannikin
open Lower Chart
set_option maxHeartbeats 4940000
set_option maxRecDepth 4946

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

theorem at_equality {f g : Box d → Nat} (e : total A f=total A g) (w : ∀ b∈A,f b≤g b)
    (u : c∈A) : f c=g c := by
  have r := List.perm_cons_erase u
  have z := total_le (A.erase c) f g
    (fun b h => w b (r.mem_iff.mpr (.tail _ h)))
  rw [total_perm r f,total_perm r g,total_cons,total_cons] at e
  have := w _ u
  omega

theorem six_cells (e : A.length=6) (g : ∀ c∈A, live b c)
    (r : ∀ c∈A, 2≤Saltator.depth b c) (t : total A (headcount b)=2^d) :
    (∀ c∈A, Saltator.depth b c≤4) ∧
      16≤total A (Saltator.depth b) ∧ total A (Saltator.depth b)≤17 := by
  have y (c) (u : c∈A) := bounds (g c u) (r c u)
  have a := total_le A _ _ (fun c u => (y c u).1)
  have h := total_le A _ _ (fun c u => (y c u).2.1)
  have w := total_le A _ _ (fun c u => (y c u).2.2)
  rw [total_plus,total_scale,total_const,e] at a
  rw [total_plus,total_scale,total_scale,total_scale,t] at h
  rw [total_scale,total_scale,total_plus,total_scale,t] at w
  have i : 0<2^d := Nat.pow_pos (by decide)
  obtain ⟨v,j,k⟩ := numeric i a h w
  have f (c) (u : c∈A) : Saltator.depth b c≤4 := by
    apply strict (g c u)
    apply at_equality (A:=A) _ (fun l m => (y l m).2.2) u
    rw [total_scale,total_scale,total_plus,total_scale,t,v,Nat.mul_comm]
  have x (c) (u : c∈A) : Saltator.depth b c+token b c=4 := by
    unfold token
    have := f c u
    omega
  have z := Sittella.sum_eq x
  rw [total_plus,total_const,e] at z
  exact ⟨f,by omega,by omega⟩

end Ternary.Bronzemannikin
