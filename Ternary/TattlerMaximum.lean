import Ternary.TattlerRate

/-! The exact maximum and two units of surplus outside the single-panel case. -/
namespace Ternary.Tattler
open Lower Chart
set_option maxHeartbeats 2610000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
open Bulbul Rosefinch

theorem maximum (l : 0<d) :
    (∀ A U : List (Box d), Mixed A U → Clean A →
      A.length+U.length=2^d+1 → A.length≤Hillstar.rate d) ∧
    (∃ A U : List (Box d), Mixed A U ∧ Clean A ∧
      A.length+U.length=2^d+1 ∧ A.length=Hillstar.rate d) := by
  refine ⟨fun _ _ h c k => (first h c (Nat.le_of_eq k)).1,?_⟩
  by_cases i : d=1
  · subst d
    obtain ⟨A,U,h,v,t⟩ := Hillstar.attained 1 (by decide)
    exact ⟨A,U,h,small_clean _,t,v⟩
  obtain ⟨_,p,h,t⟩ := Ternary.sharp d l
  have g := stair_ok (L:=Cycle.wide d) (fun b hb => pure_stair (p b hb))
  exact ⟨_,_,h,g,t,by rw [Cycle.len_wide];unfold Hillstar.rate;omega⟩

theorem two_units (h : Mixed L M) (c : Clean L) (z : ¬Panel L) :
    2^d+2 ≤ L.length+M.length := by
  by_cases t : L.length+M.length≤2^d+1
  · exact (z (panel h c t)).elim
  omega

theorem beyond (h : Mixed L M) (c : Clean L) (s : Hillstar.rate d<L.length) :
    2^d+2≤L.length+M.length := by
  by_cases k : L.length+M.length≤2^d+1
  · have := (first h c k).1
    omega
  omega

end Ternary.Tattler
