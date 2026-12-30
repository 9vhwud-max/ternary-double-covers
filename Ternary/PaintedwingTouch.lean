import Ternary.BluebirdGroups

/-! A four-symbol overlap check in each column. -/
namespace Ternary.Paintedwing
open Lower Chart
set_option maxHeartbeats 5530000
set_option maxRecDepth 5536

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly
open Bandbird
open Hihi
open Monarchfly
open Goldenthroat
open Pinkwing
open Silveryeye
open Russetwing
open Bluebird

def allows (s : Option Side) (u : Cut) :=
  match s with
  | none => true
  | some v => decide (shows u v=1)

def shared (s t : Option Side) :=
  [none,some 0,some 1,some 2].any (fun u => allows s u && allows t u)

theorem permitted (s : Option Side) (u : Cut) :
    allows s u=true ↔ ∀ v, s=some v → shows u v=1 := by
  cases s <;> simp [allows]

theorem shared_iff (s t : Option Side) :
    shared s t=true ↔ ∃ u, allows s u=true ∧ allows t u=true := by
  unfold shared
  rw [List.any_eq_true]
  constructor
  · rintro ⟨u,_,h⟩
    exact ⟨u,Bool.and_eq_true_iff.mp h⟩
  rintro ⟨u,g⟩
  refine ⟨u,?_,Bool.and_eq_true_iff.mpr g⟩
  cases u with
  | none => exact List.mem_cons_self
  | some v =>
    rcases show v=0 ∨ v=1 ∨ v=2 by omega with rfl|rfl|rfl <;> simp

def touches : {d : Nat} → Sheet d → Sheet d → Bool
  | 0, _, _ => true
  | _+1, e, f => shared e.1 f.1 && touches e.2 f.2

theorem touches_iff (e f : Sheet d) :
    touches e f=true ↔ ∃ w, Shadow e w ∧ Shadow f w := by
  induction d with
  | zero => exact ⟨fun _ => ⟨(),trivial,trivial⟩,fun _ => rfl⟩
  | succ d ih =>
    rw [touches,Bool.and_eq_true_iff,shared_iff,ih]
    constructor
    · rintro ⟨⟨u,p,q⟩,⟨w,a,b⟩⟩
      exact ⟨(u,w),⟨(permitted _ _).mp p,a⟩,(permitted _ _).mp q,b⟩
    rintro ⟨w,a,b⟩
    exact ⟨⟨w.1,(permitted _ _).mpr a.1,(permitted _ _).mpr b.1⟩,w.2,a.2,b.2⟩

end Ternary.Paintedwing
