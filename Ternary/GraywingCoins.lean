import Ternary.CanopybirdRent

/-! Count anchor contributions by distinct projected box. -/
namespace Ternary.Graywing
open Lower Chart
set_option maxHeartbeats 5110000
set_option maxRecDepth 5116

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch
variable {q : Panel d}

open Crimsonchat
open Hawkeagle
open Canopybird

variable {β : Type} {A : List α} {f : α → β} {c : β} {v : α → Nat}

noncomputable def units (A : List α) (f : α → β) (v : α → Nat) (c : β) :=
  total A (fun a => if f a = c then v a else 0)

theorem units_cast (A : List α) (f : α → β) (v : α → Nat) (c : β) :
    (units A f v c : Int) = netAt A f (fun a => (v a : Int)) c := by
  unfold units netAt
  rw [← zsum_cast]
  congr 1
  funext a
  split <;> rfl

theorem units_sum (A : List α) (f : α → β) (v : α → Nat) :
    total (keys f A) (units A f v) = total A v := by
  have h := by_key A f (fun a => (v a : Int)) (fun _ => 1)
  simp only [Int.mul_one,← units_cast,zsum_cast] at h
  exact Int.ofNat_inj.mp h

theorem unfunded (h : units A f v c = 0)
    {a : α} (ha : a ∈ A) (he : f a = c) : v a = 0 := by
  have hn := zsum_member (f:=fun b => if f b = c then (v b : Int) else 0)
    (fun b _ => by split <;> omega) ha
  rw [ite_eq_left he] at hn
  have ht := units_cast A f v c
  unfold netAt at ht
  rw [← ht,h] at hn
  omega

end Ternary.Graywing
