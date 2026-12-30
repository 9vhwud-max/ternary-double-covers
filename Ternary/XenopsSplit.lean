import Ternary.XenopsPattern

/-! The marked-shadow bound beyond the old suffix test. -/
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

theorem fails_all (l m n : Sheet d) {x y z : Sheet (d+7)}
    (h : (columns (left l) (mid m) (right n)).Perm (columns x y z)) :
    ¬(Agree false x false y ∧ Agree false z false y) := by
  apply no_order (left l) (mid m) (right n) _ _ h
  · simp [forks,left,mid,right,s,p]; omega
  · simp [forks,left,mid,right,s,p]; omega

theorem distinct (l m n : Sheet d) {W : List (List (Box (d+7)))} {K : List (Box (d+7))}
    (h : Mixed W.flatten K) (g : Solid W) (t : Templates (system l m n) W) :
    2^(d+7)+Greylag.groups W≤W.flatten.length+K.length :=
  shadow_bound h g (compatible l m n) t

end Ternary.Xenops
