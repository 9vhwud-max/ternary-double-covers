import Ternary.DuskywingHalf

/-! The remaining edge budget at each endpoint is one. -/
namespace Ternary.Pinkfoot
open Lower Chart
set_option maxHeartbeats 3790000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail Duskywing
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem count_perm {A : List (Box d)} (p : L.Perm A) (x : Window d) :
    duos L (lit x)=duos A (lit x) := by
  induction p with
  | nil => rfl
  | cons a r ih => rw [duos,duos,total_perm r,ih]
  | swap a b V => simp only [duos,total_cons,litSwap x a b];omega
  | trans _ _ ih ij => exact ih.trans ij

def Thin (L : List (Box d)) (x : Window d) :=
  count L x=0 ∧ duos L (lit x)=3

theorem diag_off (h : Thin L x) (u : b∈L) : lit x b b=0 := by
  have k : oddHit x b≤count L x := member _ u
  rw [lit,loop]
  exact Nat.eq_zero_of_le_zero (Nat.le_trans k (Nat.le_of_eq h.1))

theorem endpoints (h : CometCore.Twice L) (p : Thin L x) (u : b∈L) (v : c∈L)
    (m : Mark b c x) : ∃ A, L.Perm (b::c::A) ∧
    total A (lit x b)=1 ∧ total A (lit x c)=1 ∧ duos A (lit x)=0 := by
  have e : b≠c := by
    intro e
    subst c
    exact Nat.zero_ne_one ((diag_off p u).symm.trans m)
  obtain ⟨A,q⟩ := front u v e
  have r := Sandgrouse.row_even h b x
  have s := Sandgrouse.row_even h c x
  have t := p.2
  unfold Mark at m
  rw [total_perm q,total_cons,total_cons,diag_off p u,m] at r
  rw [total_perm q,total_cons,total_cons,diag_off p v,litSwap x c b,m] at s
  rw [count_perm q,duos,total_cons,duos,m] at t
  exact ⟨A,q,by omega,by omega,by omega⟩

end Ternary.Pinkfoot
