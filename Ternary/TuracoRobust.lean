import Ternary.TuracoFees

/-! Deleting any deficit plus one mark products preserves binary independence of every pressure column. -/
namespace Ternary.Turaco
open Lower Chart
set_option maxHeartbeats 3380000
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
def gap (A M : List (Box d)) := 2^d-(A.length+M.length)

theorem minimum (r : Critical A M) (s : J.Nodup) (b : J≠[]) (q : Shields A M Q J) :
    gap A M+2≤Q.length := by
  have t := Turaco.root r s b q
  have a := r.small
  have y := Nat.two_pow_pos J.length
  unfold gap
  by_cases c : A.length+(M.length+Q.length)≤2^d
  · have v := Nat.mul_le_mul_left (2^J.length) c
    rw [Nat.mul_add,Nat.mul_one] at t
    omega
  by_cases u : A.length+(M.length+Q.length)≤2^d+1
  · have v := Nat.mul_le_mul_left (2^J.length) u
    omega
  omega

theorem robust (r : Critical A M) (s : J.Nodup) (b : J≠[]) (h : Q.length≤gap A M+1) :
    ∃ x, Odd A M J x ∧ Active.count Q x=0 := by
  apply Classical.byContradiction
  intro e
  have q : Shields A M Q J := fun x v => Nat.pos_of_ne_zero (fun t => e ⟨x,v,t⟩)
  have := minimum r s b q
  omega

/-- The rows left after any fixed deletion still detect all nonempty binary sums. -/
def Separates (A M Q : List (Box d)) :=
  ∀ J : List (Fin d), J.Nodup → J≠[] → ∃ x, Odd A M J x ∧ Active.count Q x=0

theorem stable (r : Critical A M) (h : Q.length≤gap A M+1) : Separates A M Q :=
  fun _ s b => robust r s b h

theorem obstruction (h : Double A) (z : A.length≤2^d) :
    ∃ o, ∃ D M : List (Box o), ∃ g, Tinamous.Trace D A g ∧ Critical D M ∧
      ∀ Q : List (Box o), Q.length≤gap D M+1 → Separates D M Q := by
  obtain ⟨o,D,M,g,y,r⟩ := Tody.double h z
  exact ⟨o,D,M,g,y,r,fun _ a => stable r a⟩

end Ternary.Turaco
