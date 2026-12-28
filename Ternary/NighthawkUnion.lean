import Ternary.NighthawkShort

/-! General union pooling and the zero-star and one-star regimes. -/
namespace Ternary.Nighthawk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}

theorem one_step {u : Signal d} (h : LegalBit u) (w) : u w≤1 := by
  rcases h with ⟨C,_,_,rfl⟩|⟨C,_,rfl⟩
  · unfold bit;omega
  exact digit _ _

/-- Union coverage suffices here; no exclusive-or equation is needed. -/
theorem pooling (h : Good S f) (e : Covered S f M) :
    2^d≤Railbird.base S f+M.length+spill S f := by
  induction d with
  | zero =>
    have k : total S (fun a => f a ())=Railbird.base S f := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro a m
      exact (Nat.mod_eq_of_lt (show f a ()<2 from Nat.lt_succ_of_le (one_step (h a m) ()))).symm
    have y := e ()
    rw [k] at y
    have u := total_le M (mark ()) (fun _ => 1) (fun b _ => by unfold mark;omega)
    rw [total_const,Nat.one_mul] at u
    rw [Nat.pow_zero];omega
  | succ d ih =>
    have t := four_mono (fun x => ih (branch_good h x) (branch_cover e x))
    rw [four_add,tariffs] at t
    rw [Nat.pow_succ,spill]
    simp only [Greylag.four] at t ⊢
    omega

def nextTag (t : Nat) (x : Cut) := if x.isSome then t else t+1

def Ready (t : Nat) (S : List α) (f : α → Signal d) :=
  Good S f ∧ (t=0 → Start S f) ∧ (t≤1 → Clean S f)

theorem stays {t : Nat} (h : Ready t S g) (x) : Ready (nextTag t x) S (lower g x) := by
  refine ⟨branch_good h.1 _,?_⟩
  cases x with
  | some a => exact ⟨fun e => start_letter (h.2.1 e) a,fun e => clean_letter (h.2.2 e) a⟩
  | none =>
    change (t+1=0 → _) ∧ (t+1≤1 → _)
    exact ⟨fun e => False.elim (by omega), fun e => star_clean (h.2.1 (by omega))⟩

end Ternary.Nighthawk
