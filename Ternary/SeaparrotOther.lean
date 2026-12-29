import Ternary.FairybirdThree

/-! On every remaining nonzero row a dependence needs a second pressure. -/
namespace Ternary.Seaparrot
open Lower Chart
set_option maxHeartbeats 3440000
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
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
open Redstart
open Stilts
open Wheatears
open Cattleegret
open Crake
variable {Q : List (Box d)} {e : Nat}
open Firefinch
open Greatauk
open Crossbill
variable {o : Nat} {D P : List (Box o)} {g : Fin o → Fin d}
open Tody
variable {J : List (Fin d)}
open Turaco
variable {n : Nat} {K : List (Fin o)}
variable {k l : Fin d}
open Woodsnipe
open Fairybird
variable {w : Window d}
/-- A one in a pressure column, on a row left after the prescribed deletions. -/
def Lit (A M Q : List (Box d)) (i : Fin d) (w : Window d) :=
  Active.count A w=0 ∧ Active.count M w=0 ∧ Active.count Q w=0 ∧ Weka.Pressure A i w

theorem spoke (a : Lit A M Q i w) (b : Lit A M Q k w) (e : k≠i) :
    Weka.Spoke A k i := ⟨e.symm,w,b.2.2.2,a.2.2.2.1⟩

theorem other (s : J.Nodup) (m : i∈J) (q : Shields A M Q J) (a : Lit A M Q i w) :
    ∃ k, k∈J ∧ k≠i ∧ Lit A M Q k w := by
  obtain ⟨H,b,t,_⟩ := Campion.last s m
  have z : hits A J w%2≠1 := by
    intro v
    have := q w ⟨a.1,a.2.1,v⟩
    rw [a.2.2.1] at this
    omega
  rw [Campion.perm t] at z
  have y : hits A (H++[i]) w=hits A H w+1 := by
    unfold hits total
    simp [yes a.2.2.2]
  obtain ⟨k,h,p⟩ := Cattleegret.witness A H w (by omega)
  have e : k≠i := by
    intro v
    exact (List.nodup_append.mp b).2.2 _ h i List.mem_cons_self v
  exact ⟨k,t.mem_iff.mpr (List.mem_append.mpr (.inl h)),e,a.1,a.2.1,a.2.2.1,p⟩

theorem zero (r : Critical A M) (s : J.Nodup) (q : Shields A M Q J)
    (v : Q.length≤2*Turaco.gap A M+4) (m : i∈J) (w : Window d) :
    ¬Lit A M Q i w := by
  intro a
  obtain ⟨k,y,e,b⟩ := other s m q a
  have := arrow r s m q y (spoke a b e)
  have := rent_le A M i
  have := Firefinch.limit Q [(i,none)]
  omega

end Ternary.Seaparrot
