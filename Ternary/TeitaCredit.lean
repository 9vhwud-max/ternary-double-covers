import Ternary.TeitaEight

/-! Each closed class now pays at least 653 units per member under the degree obstruction. -/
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

open Velvetwing Mountainjay Pochard Redshank Heronbill Quailthrush

theorem class_eight (h : DawnMix.Mixed L M) (z : Reduced L M)
    (u : b∈L) (y : ¬OpenClass L b) : 8≤Pochard.size L b := by
  obtain ⟨A,C,s,v,e⟩ := Barnowl.extract u y
  rw [←e]
  exact eight h z s (List.length_pos_of_mem v)

theorem credit (h : DawnMix.Mixed L M) (z : Reduced L M) :
    2*closed (fun _ => 1) L+closed (fun r => r-7) L≤closed (fun r => r-5) L := by
  unfold closed
  rw [←total_scale,←total_plus]
  apply total_le
  intro b u
  unfold closedAt
  split
  · simp
  next y =>
    have v := class_eight h z u y
    simp only [Nat.mul_one]
    omega

theorem deficit (h : DawnMix.Mixed L M) (z : Reduced L M)
    (t : L.length+M.length+k≤2^d) :
    1440*L.length+2520*k+653*closed (fun _ => 1) L+179*closed (fun r => r-7) L≤
      568*CometInd.edges L := by
  have := Greenfinch.deficit h z t
  have := credit h z
  omega

end Ternary.Teita
