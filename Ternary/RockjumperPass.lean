import Ternary.RockjumperGuard

/-! Returning from the last slot preserves the source test. -/
namespace Ternary.Rockjumper
open Lower Chart
set_option maxHeartbeats 2640000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
open Shoveler
variable {r : Nat} {u : Cut} {C Q : List (Box (d+3))}
theorem cross_tip (t : Tip u Pair C B) (m : Tip u AnySide Q P)
    (h : Trigger C Q y (sn w u)) : Trigger B P y w := by
  obtain ⟨x,z,f⟩ := h
  rw [field_tip t] at f
  have a := through t (show Window (d+2) from (y,none,w))
  have b := through m (show Window (d+2) from (y,none,w))
  exact ⟨a.symm.trans x,b.symm.trans z,f⟩

theorem guard_tip (f : ∀ u, ∃ B P, Tip u Pair C B ∧ Tip u AnySide Q P ∧ Guard B P) :
    Guard C Q := by
  intro y x h
  obtain ⟨w,u,rfl⟩ := finish (d:=d) x
  obtain ⟨B,P,t,m,g⟩ := f u
  have k := cross_tip t m h
  obtain ⟨p,j⟩ := g y w k
  refine ⟨fun v => tip_lit (commute t (some v)) (p v),?_⟩
  rw [sn_stars]
  cases u with
  | none =>
    have r := k.2.2
    rw [no_pair t] at r
    contradiction
  | some => exact j

theorem shield_tip (l : r≤d)
    (f : ∀ u, ∃ A M, Tip u Pair B A ∧ Tip u AnySide P M ∧ Shield r A M) :
    Shield r B P := by
  induction r generalizing d with
  | zero =>
    apply tip_wide
    intro u
    obtain ⟨A,M,t,_,w⟩ := f u
    exact ⟨A,t,w⟩
  | succ r ih =>
    cases d with
    | zero => omega
    | succ d =>
      constructor
      · apply guard_tip
        intro u
        obtain ⟨A,M,t,m,h⟩ := f u
        exact ⟨A,M,t,m,h.1⟩
      intro v
      apply ih (d:=d) (by omega)
      intro u
      obtain ⟨A,M,t,m,h⟩ := f u
      exact ⟨_,_,commute t v,commute m v,h.2 v⟩

end Ternary.Rockjumper
