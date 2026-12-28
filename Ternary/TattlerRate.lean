import Ternary.TattlerPanel

/-! A sharp cap at the first surplus in arbitrary dimension. -/
namespace Ternary.Tattler
open Lower Chart
set_option maxHeartbeats 2610000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
open Bulbul Rosefinch

theorem pure_limit (h : Mixed L M) (p : Pure L) (k : L.length+M.length≤2^d+1) :
    L.length ≤ Hillstar.rate d := by
  by_cases a : d=4
  · subst d
    have t := Hillstar.four h
    change L.length ≤ 8
    omega
  have t := (Tilia.maxima p (mixed_even h)).1
  unfold Tilia.ceiling at t
  unfold Hillstar.rate
  (repeat' split at t) <;> omega

theorem row_step (h : Mixed B P) (c : Clean B) (k : Thin B P)
    (f : flat B) (b : B≠[]) :
    ∃ M, Mixed (Row B) M ∧ Clean (Row B) ∧ (Row B).length+M.length≤2^d+1 := by
  obtain ⟨v,e⟩ := flat_row f b
  refine ⟨crop (some v) P,?_⟩
  rw [←e]
  exact ⟨mixed_at h v,c.2 _,(unit_step h c k b).1 v⟩

/-- The first-surplus rate is valid in every dimension. -/
theorem first (h : Mixed L M) (c : Clean L) (k : L.length+M.length≤2^d+1) :
    L.length ≤ Hillstar.rate d ∧
      (¬Pure L → ∃ j, j<d ∧ L.length ≤ Hillstar.rate j) := by
  induction d with
  | zero =>
    have p : Pure L := fun _ _ => trivial
    exact ⟨pure_limit h p k,fun n => (n p).elim⟩
  | succ d ih =>
    by_cases p : Pure L
    · exact ⟨pure_limit h p k,fun n => (n p).elim⟩
    have t := stem h c k
    have f := (show Pure L ∨ flat L ∧ Stem (Row L) from t).resolve_left p
    have b : L≠[] := by intro e; subst L; exact p (fun _ g => by contradiction)
    obtain ⟨U,g,x,y⟩ := row_step h c k f.1 b
    have z := (ih g x y).1
    have q : (Row L).length=L.length := by simp [Row]
    rw [q] at z
    exact ⟨Nat.le_trans z (by unfold Hillstar.rate;omega),fun _ => ⟨d,by omega,z⟩⟩

theorem reached (h : Mixed L M) (c : Clean L)
    (k : L.length+M.length≤2^d+1) (l : 2≤d) (s : 2*d≤L.length) :
    Pure L ∧ L.length=2*d := by
  obtain ⟨q,v⟩ := first h c k
  unfold Hillstar.rate at q
  refine ⟨?_,by omega⟩
  apply Classical.byContradiction
  intro n
  obtain ⟨j,m,r⟩ := v n
  unfold Hillstar.rate at r
  omega

end Ternary.Tattler
