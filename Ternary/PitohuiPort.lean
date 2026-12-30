import Ternary.RockthrushBalance

/-! A nonzero signed factor forces a common letter. -/
namespace Ternary.Pitohui
open Lower Chart
set_option maxHeartbeats 5290000
set_option maxRecDepth 5296

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush

def dots (c : Box d) (w : Window d) := mark w c

def letters (a : Option Side) (s : Side) :=
  port a (some 0)*shows (some 0) s +
  port a (some 1)*shows (some 1) s +
  port a (some 2)*shows (some 2) s

theorem dots_shift (c : Box (d+1)) (u : Cut) (w : Window d) :
    dots c (u,w)=shows u c.1*dots c.2 w := by
  change overlap u c.1 * vol w c.2 % 2 = (overlap u c.1%2)*(vol w c.2%2)
  rw [Nat.mul_mod]
  have ht : overlap u c.1%2 ≤ 1 := by omega
  have hs : vol w c.2%2 ≤ 1 := by omega
  exact Nat.mod_eq_of_lt (by have := Nat.mul_le_mul ht hs; omega)

theorem dots_split (e : Sheet (d+1)) (c : Box (d+1)) (t : Bool) :
    scan e t (dots c) =
      port e.1 none * shows none c.1 * scan e.2 (!t) (dots c.2) +
      letters e.1 c.1 * scan e.2 t (dots c.2) := by
  rw [scan_split]
  simp only [dots_shift,scan_mul,letters,Nat.add_mul,Nat.mul_assoc]

theorem common_slot (a : Option Side) (r s : Side)
    (h : match a with | none => isPair r=1 | some v => r=v)
    (q : letters a s ≠ port a none * shows none s) :
    ∃ x, r.hit x=1 ∧ s.hit x=1 := by
  cases a with
  | none =>
    cases r <;> cases s <;> rename_i v w <;> revert v w <;> decide
  | some v =>
    change r=v at h
    subst v
    cases r <;> cases s <;> rename_i v w <;> revert v w <;> decide

end Ternary.Pitohui
