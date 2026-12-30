import Ternary.ForestkingForks

/-! A conflict that rules out a common ordering. -/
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

theorem alternatives (e f g : Sheet d) (p q r : Bool)
    (a : Agree p e q f) (b : Agree r g q f) :
    forks e f g ≤ cap p q ∨ forks g f e ≤ cap r q := by
  induction d generalizing p q r with
  | zero => exact Or.inl (Nat.zero_le _)
  | succ d ih =>
    have t := ih e.2 f.2 g.2 _ _ _ a.2 b.2
    have u := cap_decrease p q e.1 f.1
    have v := cap_decrease r q g.1 f.1
    by_cases h : e.1=none ∧ f.1=none ∧ g.1≠none
    · by_cases z : cap p q=0
      · exact Or.inr (by rw [first_fork a h z]; exact Nat.zero_le _)
      have w : cap (encountered p e.1) (encountered q f.1)=0 := by
        simp [encountered,h.1,h.2.1,cap]
      simp only [forks, ite_eq_left h, ite_eq_right (show ¬ (g.1=none ∧ f.1=none ∧ e.1≠none)
        from fun j => h.2.2 j.1)]
      omega
    by_cases l : g.1=none ∧ f.1=none ∧ e.1≠none
    · by_cases z : cap r q=0
      · exact Or.inl (by rw [first_fork b l z]; exact Nat.zero_le _)
      have w : cap (encountered r g.1) (encountered q f.1)=0 := by
        simp [encountered,l.1,l.2.1,cap]
      simp only [forks, ite_eq_right h, ite_eq_left l]
      omega
    simp only [forks, ite_eq_right h, ite_eq_right l]
    omega

theorem obstruction (e f g : Sheet d) (l : 2≤forks e f g) (h : 2≤forks g f e) :
    ¬(Agree false e false f ∧ Agree false g false f) := by
  intro k
  have z := alternatives e f g false false false k.1 k.2
  have w : cap false false=1 := rfl
  omega

end Ternary.Forestking
