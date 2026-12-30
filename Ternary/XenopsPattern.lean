import Ternary.ForestkingColumns

/-! Three prefixes with independently chosen suffixes. -/
namespace Ternary.Xenops
open Lower Chart
set_option maxHeartbeats 5550000
set_option maxRecDepth 5556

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
open Paintedwing
open Forestking

def s : Option Side := some (.one 0)
def p : Option Side := some (.omitOne 0)

def left (l : Sheet d) : Sheet (d+7) := (none,none,s,s,s,none,p,l)
def mid (m : Sheet d) : Sheet (d+7) := (none,none,none,none,p,s,none,m)
def right (n : Sheet d) : Sheet (d+7) := (s,s,none,none,none,p,s,n)

def system (l m n : Sheet d) : List (Sheet (d+7)) := [left l,mid m,right n]

theorem compatible (l m n : Sheet d) : Coherent (system l m n) := by
  intro x a y b
  simp only [system,List.mem_cons,List.not_mem_nil,or_false] at a b
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl
  all_goals first
    | exact fun h _ _ _ => h
    | exact (accepts_iff _ _).mp (by rfl)

theorem accepts_all (l m n : Sheet d) : checkList (system l m n)=true :=
  (check_iff _).mpr (compatible l m n)

end Ternary.Xenops
