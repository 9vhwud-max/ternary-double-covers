import Ternary.MoonbirdTwo

/-! Joint physical windows from a visible occurrence. -/
namespace Ternary.Humminghawk
open Lower Chart
set_option maxHeartbeats 5320000
set_option maxRecDepth 5326

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush
open Pitohui
open Starchaser
open Moonbird

def Separated (e f : Sheet d) := ∀ w, strip e w=1 → strip f w=0

theorem split_strip {E : Sheet (d+1)} {W : Window (d+1)} (h : strip E W=1) :
    port E.1 W.1=1 ∧ strip E.2 W.2=1 := by
  rw [strip_succ] at h
  exact ⟨Nat.eq_one_of_mul_eq_one_right h,Nat.eq_one_of_mul_eq_one_left h⟩

theorem port_common (a k : Option Side) (u : Cut) (s : Side)
    (m : match k with | none => isPair s=1 | some r => s=r)
    (h : port a u=1) (v : overlap u s ≠ 0) :
    ∃ t, port a t=1 ∧ port k t=1 := by
  cases k with
  | none => exact ⟨u,h,rfl⟩
  | some r =>
    change s=r at m
    subst r
    cases u with
    | none =>
      cases a with
      | some t => contradiction
      | none =>
        obtain ⟨x,hx⟩ : ∃ x, s.hit x=1 := by
          clear v;cases s <;> rename_i y <;> revert y <;> decide
        exact ⟨some x,rfl,hx⟩
    | some x =>
      refine ⟨some x,h,?_⟩
      change s.hit x≠0 at v
      exact (side01 _ _).resolve_left v

theorem common_window (h : strip e w=1) (m : Matches f b) (q : vol w b≠0) :
    ∃ r, strip e r=1 ∧ strip f r=1 := by
  induction d with
  | zero => exact ⟨(),rfl,rfl⟩
  | succ d ih =>
    have a := split_strip h
    obtain ⟨x,g,p⟩ := port_common e.1 f.1 w.1 b.1 m.1 a.1
      (fun z => q (by rw [vol,z,Nat.zero_mul]))
    obtain ⟨y,i,j⟩ := ih a.2 m.2 (fun z => q (by rw [vol,z,Nat.mul_zero]))
    exact ⟨(x,y),(strip_succ e (x,y)).trans (by simp [g,i]),
      (strip_succ f (x,y)).trans (by simp [p,j])⟩

end Ternary.Humminghawk
