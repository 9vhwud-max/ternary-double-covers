import Ternary.FirefinchAvoid

/-! Two symbols per axis are always simultaneously repairable by one box. -/
namespace Ternary.Greatauk
open Lower Chart
set_option maxHeartbeats 3320000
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
theorem pair (u v : Cut) : ∃ s : Side, shows u s=1 ∧ shows v s=1 := by
  have t : ∀ a b : Cut, ∃ i : Fin 3,
      (shows a (.one i)=1 ∧ shows b (.one i)=1) ∨
      (shows a (.omitOne i)=1 ∧ shows b (.omitOne i)=1) := by
    intro a b
    rcases choices a with rfl|rfl|rfl|rfl <;>
      rcases choices b with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨i,p|p⟩ := t u v
  · exact ⟨.one i,p⟩
  exact ⟨.omitOne i,p⟩

theorem box_of (g : Fin d → Side) : ∃ a : Box d, ∀ i, axis a i=g i := by
  induction d with
  | zero => exact ⟨(),fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨a,t⟩ := ih (fun i => g i.succ)
    refine ⟨(g 0,a),?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact t i

theorem hits_one {w : Window d} {a : Box d}
    (h : ∀ i, shows (axis w i) (axis a i)=1) : oddHit w a=1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have t : overlap w.1 a.1%2=1 := h 0
    have e : vol w.2 a.2%2=1 := ih (w:=w.2) (a:=a.2) (fun i => h i.succ)
    change overlap w.1 a.1 * vol w.2 a.2 %2=1
    rw [Nat.mul_mod,t,e]

def Narrow (Z : Window d → Prop) (i : Fin d) :=
  ∃ u v : Cut, ∀ w, Z w → axis w i=u ∨ axis w i=v

theorem patch {Z : Window d → Prop} (h : ∀ i, Narrow Z i) :
    ∃ a : Box d, ∀ x, Z x → 0<Active.count [a] x := by
  have g (i : Fin d) : ∃ s : Side, ∀ x, Z x → shows (axis x i) s=1 := by
    obtain ⟨u,v,b⟩ := h i
    obtain ⟨s,a,c⟩ := pair u v
    refine ⟨s,fun x k => ?_⟩
    rcases b x k with t|t
    · rw [t,a]
    rw [t,c]
  obtain ⟨a,t⟩ := box_of (fun i => Classical.choose (g i))
  refine ⟨a,fun x k => ?_⟩
  have m : oddHit x a=1 := hits_one (by
    intro i
    rw [t]
    exact Classical.choose_spec (g i) x k)
  simp [Active.count,m]

end Ternary.Greatauk
