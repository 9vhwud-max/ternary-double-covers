import Ternary.ThrushSeven

/-! Realizing many distinct pivots at each position of one triangular order. -/
namespace Ternary.Whiteeye
open Lower Chart
set_option maxHeartbeats 3570000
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
open Flyeater
variable {q₀ w₀ w s m a : Nat}
open Thrush
variable {n t : Nat}
/-- One bank for each pivot, avoiding all the coordinates of its tail. -/
def Pivot (A D Q : List (Box d)) (W : List (Window d)) (J : List (Fin d))
    (i : Fin d) (x : Window d) :=
  Pintail.NewRow A D J i x ∧ x ∉ W ∧ Active.count Q x=0

theorem disjoint (p : Pivot A D Q W J i x) {j : Fin d} (m : j∈J)
    (b : Pivot A D Q W K j x) : False :=
  p.1.2.2 _ m b.1.1

theorem bank (a : Ready A D W R J i) (n : Nat) (z : ∀ w<n, R Q.length w) :
    ∃ Z : List (Window d), Z.Nodup ∧ Z.length=n ∧ ∀ x∈Z, Pivot A D Q W J i x := by
  induction n with
  | zero => exact ⟨[],by simp,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨Z,u,e,t⟩ := ih (fun w y => z w (by omega))
    obtain ⟨x,g,l,v,m⟩ := a Q Z (z Z.length (by omega))
    refine ⟨x::Z,List.nodup_cons.mpr ⟨m,u⟩,by rw [List.length_cons,e],?_⟩
    intro y h
    rcases List.mem_cons.mp h with rfl|b
    · exact ⟨g,l,v⟩
    exact t _ b

/-- All banks realized together on the original windows. -/
inductive Banks (A D Q : List (Box d)) (W : List (Window d)) (n : Nat) :
    List (Fin d) → List (Window d) → Prop where
  | nil : Banks A D Q W n [] []
  | cons {J : List (Fin d)} {i : Fin d} {U Z : List (Window d)}
      (s : U.Nodup) (l : U.length=n) (p : ∀ x∈U, Pivot A D Q W J i x)
      (tail : Banks A D Q W n J Z) : Banks A D Q W n (i::J) (U++Z)

theorem column (h : Banks A D Q W n J Z) (u : x∈Z) :
    ∃ i∈J, Pressure A i x := by
  induction h with
  | nil => contradiction
  | @cons J i S T _ _ p _ ih =>
    rcases List.mem_append.mp u with a|a
    · exact ⟨i,List.mem_cons_self,(p _ a).1.1⟩
    obtain ⟨k,l,g⟩ := ih a
    exact ⟨k,List.mem_cons_of_mem _ l,g⟩

end Ternary.Whiteeye
