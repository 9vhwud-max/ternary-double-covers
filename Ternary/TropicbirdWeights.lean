import Ternary.GannetBudget

/-! Weighted ordinary and mask occurrences. -/
namespace Ternary.Tropicbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- Prices record membership in the mask list without expanding a mask into two boxes. -/
def units (a : Item d) := if a.2 then 2 else 1

def weighted (L : List (Item d)) (f : Box d → Nat) :=
  total L fun a => units a * f a.1

def Twice (L : List (Item d)) : Prop := ∀ x, weighted L (fun c => hit c x) = 2

theorem units_range (a : Item d) : units a = 1 ∨ units a = 2 := by
  unfold units; split <;> simp

theorem tagged (S M : List (Box d)) (h : DawnMix.Mixed S M) : Twice (tag S M) := by
  intro x
  have t : total (M.map fun b => (b,true)) (fun a : Item d => units a * hit a.1 x) =
      2*tally M x := by
    change _ = 2 * total M (fun b => hit b x)
    rw [← total_scale]
    simp [total,units,Function.comp_def]
  have g : total (S.map fun b => (b,false)) (fun a : Item d => units a * hit a.1 x) =
      tally S x := by simp [total,units,tally,Function.comp_def]
  have q (B A : List (Item d)) (f : Item d → Nat) : total (B++A) f = total B f + total A f := by
    simp [total]
  rw [weighted,tag,q,g,t]
  exact h x

theorem ordinary (B : List (Box d)) (h : Double B) : Twice (tag B []) :=
  tagged _ _ (by intro x; rw [h x]; rfl)

theorem wnil (f : Box d → Nat) : weighted [] f = 0 := rfl

theorem wcons (a : Item d) (L : List (Item d)) (f : Box d → Nat) :
    weighted (a :: L) f = units a * f a.1 + weighted L f := by
  simp [weighted]

theorem wle {f g : Box d → Nat} (p : ∀ b, f b ≤ g b) (L : List (Item d)) :
    weighted L f ≤ weighted L g :=
  total_le _ _ _ (fun a _ => Nat.mul_le_mul_left _ (p a.1))

theorem wplus (L : List (Item d)) (f g : Box d → Nat) :
    weighted L (fun b => f b + g b) = weighted L f + weighted L g := by
  simp only [weighted,Nat.mul_add,total_plus]

theorem wscale (L : List (Item d)) (k : Nat) (f : Box d → Nat) :
    weighted L (fun b => k*f b) = k * weighted L f := by
  unfold weighted
  simp only [Nat.mul_left_comm _ k,total_scale]

theorem wz (L : List (Item d)) : weighted L (fun _ => 0) = 0 := by
  simp [weighted,total_const]

theorem interchange (A : List α) (B : List β) (f : α → β → Nat) :
    total A (fun i => total B (f i)) = total B (fun j => total A fun i => f i j) := by
  induction A with
  | nil => simp [total_const]
  | cons a A ih => simp only [total_cons,ih,total_plus]

end Ternary.Tropicbird
