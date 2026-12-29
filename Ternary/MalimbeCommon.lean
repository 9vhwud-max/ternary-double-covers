import Ternary.WoodshrikeShare

/-! Exact accounting for shared and exclusive occurrences at two letters. -/
namespace Ternary.Malimbe
open Lower Chart
set_option maxHeartbeats 4900000
set_option maxRecDepth 4906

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

/-- Separate the one shared pair side from all other sides through the given letter. -/
def common (G : List (Box (d+1))) (j : Fin 3) :=
  (G.filter (fun b => decide (b.1=Side.omitOne j))).map (fun b => b.2)

def extra (G : List (Box (d+1))) (j v : Fin 3) :=
  (G.filter (fun b => port b.1 (some v) && decide (b.1≠Side.omitOne j))).map (fun b => b.2)

theorem common_size (G : List (Box (d+1))) (j : Fin 3) :
    (common G j).length+orders G none+orders G (some j)=
      G.length+orders (group G (some j)) none := by
  induction G with
  | nil => rfl
  | cons b G ih =>
    rw [next_order,next_order,List.length_cons]
    have c : (common (b::G) j).length=(if b.1=Side.omitOne j then 1 else 0)+
        (common G j).length := by
      by_cases t : b.1=Side.omitOne j <;> simp [common,t,Nat.add_comm]
    have k : orders (group (b::G) (some j)) none=
        (if port b.1 (some j) then val b.1 none else 0)+orders (group G (some j)) none := by
      by_cases t : port b.1 (some j)=true <;> simp [group,t,next_order]
    have e (s : Side) (v : Fin 3) :
        (if s=Side.omitOne v then 1 else 0)+val s none+val s (some v)=
          1+(if port s (some v) then val s none else 0) := by
      cases s <;> rename_i i <;> revert i v <;> decide +kernel
    rw [c,k]
    have := e b.1 j
    omega

theorem separate_section (G : List (Box (d+1))) (q : j≠v) :
    (projected G (some v)).Perm (common G j++extra G j v) := by
  induction G with
  | nil => exact .refl _
  | cons b G ih =>
    by_cases h : b.1=Side.omitOne j
    · simpa [projected,group,common,extra,List.filter_cons,h,port,Side.hit,Ne.symm q,q] using ih.cons b.2
    by_cases p : port b.1 (some v)=true
    · have r := (ih.cons b.2).trans
        (List.perm_middle (a:=b.2) (l₁:=common G j) (l₂:=extra G j v)).symm
      simpa [projected,group,common,extra,List.filter_cons,p,h] using r
    simpa [projected,group,common,extra,List.filter_cons,p,h] using ih

theorem section_size (G : List (Box (d+1))) (q : j≠v) :
    orders G (some v)=(common G j).length+(extra G j v).length :=
  (projection_size G _).symm.trans ((separate_section G q).length_eq.trans (List.length_append ..))

theorem section_mass (G : List (Box (d+1))) (q : j≠v) (p : Point d) :
    tally G (v,p)=tally (common G j++extra G j v) p :=
  (letter G v p).symm.trans (total_perm (separate_section G q) (fun b => hit b p))

end Ternary.Malimbe
