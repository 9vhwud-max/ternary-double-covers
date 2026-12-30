import Ternary.ForestkingOrder

/-! Invariance of the obstruction under simultaneous column permutations. -/
namespace Ternary.Forestking
open Lower Chart
set_option maxHeartbeats 5540000
set_option maxRecDepth 5546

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

abbrev Trio := Option Side × Option Side × Option Side

def columns : {d : Nat} → Sheet d → Sheet d → Sheet d → List Trio
  | 0, _, _, _ => []
  | _+1, e, f, g => (e.1,f.1,g.1)::columns e.2 f.2 g.2

def value (x : Trio) := if x.1=none ∧ x.2.1=none ∧ x.2.2≠none then 1 else 0

def mirror (x : Trio) : Trio := (x.2.2,x.2.1,x.1)

theorem fork_sum (e f g : Sheet d) :
    ((columns e f g).map value).sum = forks e f g ∧
    ((columns e f g).map (value ∘ mirror)).sum = forks g f e := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨l,r⟩ := ih e.2 f.2 g.2
    simp only [columns, List.map_cons, List.sum_cons, l, r, forks]
    exact ⟨rfl,rfl⟩

theorem perm_total {l r : List Nat} (h : l.Perm r) : l.sum=r.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem no_order (e f g : Sheet d) (l : 2≤forks e f g) (r : 2≤forks g f e)
    {x y z : Sheet d} (s : (columns e f g).Perm (columns x y z)) :
    ¬(Agree false x false y ∧ Agree false z false y) := by
  have a := perm_total (s.map value)
  have b := perm_total (s.map (value ∘ mirror))
  rw [(fork_sum e f g).1, (fork_sum x y z).1] at a
  rw [(fork_sum e f g).2, (fork_sum x y z).2] at b
  exact obstruction x y z (a ▸ l) (b ▸ r)

end Ternary.Forestking
