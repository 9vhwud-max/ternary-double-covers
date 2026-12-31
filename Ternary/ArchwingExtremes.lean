import Ternary.ArchwingLower

/-! Counterexample obstruction and the wholly inactive case. -/
namespace Ternary.Archwing
open Cycle Lift
set_option maxHeartbeats 6980000
set_option maxRecDepth 6986

open Rustywing (Hue)
open Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay
open Nightsun
open Firelark
open Nightjay
open Thistlejay

def compatible (P : Family d) := ∃ A : Chart d, Admissible A P

theorem exact_list {L : List (Box d)} (c : Double L)
    (h : compatible (d:=d) (fun b => b∈L)) : 2^d < L.length := by
  obtain ⟨A,j⟩ := h
  exact strict A _ j (fun _ t => t) c

theorem obstruction {L : List (Box d)} (c : Double L) (s : L.length≤2^d)
    (A : Chart d) : ¬Admissible A (fun b => b∈L) :=
  fun h => (Nat.not_lt_of_ge s) (exact_list c ⟨A,h⟩)

theorem inactive (A : Chart d) (P : Family d) (h : Admissible A P)
    (t : missing A=d) {L : List (Box d)}
    (u : ∀ b∈L, P b) (c : ∀ x, tally L x=k) :
    L.length=k*2^d := by
  have e (r : Chart d) : bonus A r=scale r := by
    have j : ∀ n (B : Chart n), missing B≤n ∧
        (missing B=n → ∀ y : Chart n, bonus B y=scale y) := by
      intro n
      induction n with
      | zero => exact fun _ => ⟨Nat.le_refl _,fun _ _ => rfl⟩
      | succ n ih =>
        intro B
        have p := ih B.2
        rw [missing]
        cases g : B.1 with
        | none => simp; omega
        | some m =>
          refine ⟨by simp; omega,?_⟩
          intro o y
          rw [bonus,scale,g,p.2 (by simp at o; omega)]
          cases y.1 <;> rfl
    exact (j _ A).2 t r
  have w (r : Chart d) : charge L up A r=k*scale r := by
    have a := reflect A r P h u c
    rcases quiet A r with z|⟨_,z⟩
    · rw [e] at z
      exact (Nat.ne_of_gt (factor r) z).elim
    have l : charge L up A r=charge L down A r := by
      unfold charge
      rw [show product up A r=product down A r from funext z]
    rw [Nat.mul_assoc] at a
    omega
  have v := congrArg over (funext w)
  rw [total_charge,scale_out,total_scale,Nat.mul_left_comm] at v
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) v

end Ternary.Archwing
