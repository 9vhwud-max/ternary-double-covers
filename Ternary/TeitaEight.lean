import Ternary.RedwingCensus

/-! No solid all-pair example exists at order seven; every reduced ordinary component has at least eight members. -/
namespace Ternary.Teita
open Lower Chart
set_option maxHeartbeats 4970000
set_option maxRecDepth 4976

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
open Redwing

theorem pure_impossible (h : CometCore.Twice A) (z : Solid A) (e : A.length=7)
    (u : Elm.Pure A) : False := by
  have := from_rows h z u e
  obtain ⟨n,a,b⟩ := band (all_columns h z e u)
  omega

theorem solid_seven (h : CometCore.Twice A) (z : Solid A) (e : A.length=7) : Pay A 7 := by
  apply Classical.byContradiction
  intro w
  cases d with
  | zero =>
    match A with
    | [] | [_] => simp at e
    | a::b::B => exact z.different (.refl _) (by intro;rfl)
  | succ d =>
    obtain ⟨V,k,f,n,_,u⟩ := to_pairs h z e w
    exact pure_impossible k f n u

theorem eight (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L A C) (p : 0<A.length) : 8≤A.length := by
  have t := Yellowfront.seven h z s p
  by_cases y : A.length=7
  · have g := Nightowl.exchange h z s p
    rw [y] at g
    exact False.elim (g (solid_seven (s.left (Pipipi.ordinary h)) (on_part h z s) y))
  omega

end Ternary.Teita
