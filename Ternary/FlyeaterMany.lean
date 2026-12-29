import Ternary.FlyeaterSteps

/-! From resilience to a list of distinct witnesses for each nonempty subfamily. -/
namespace Ternary.Flyeater
open Lower Chart
set_option maxHeartbeats 3550000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird
variable {R : Nat → Nat → Prop} {Z : List (Window d)}
/-- This avoids cardinality conventions: construct an actual list
of distinct witnesses for the specified binary sum. -/
theorem many (h : Stair A D W R J) (l : K ⊆ J) (s : K.Nodup) (t : K≠[])
    (n : Nat) (v : ∀ w<n, R Q.length w) :
    ∃ Z : List (Window d), Z.Nodup ∧ Z.length=n ∧ ∀ x∈Z, Witness A D Q W K x := by
  induction n with
  | zero => exact ⟨[],by simp,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨Z,y,e,r⟩ := ih (fun w z => v w (by omega))
    obtain ⟨x,m,p⟩ := isolate h l s t (Z:=Z) (v Z.length (by omega))
    refine ⟨x::Z,List.nodup_cons.mpr ⟨m,y⟩,by rw [List.length_cons,e],?_⟩
    intro z g
    rcases List.mem_cons.mp g with rfl|c
    · exact p
    exact r _ c

theorem parity (h : Witness A D Q W K x) :
    Turaco.Odd A D K x ∧ Active.count Q x=0 :=
  ⟨⟨h.2.1,h.2.2.1,by rw [h.2.2.2.2]⟩,h.2.2.2.1⟩

end Ternary.Flyeater
