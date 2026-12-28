import Ternary.BaldibisShell

/-! A two-star zero debits a high line, and a three-star zero debits three half prices. -/
namespace Ternary.Baldibis
open Lower Chart
set_option maxHeartbeats 2840000
set_option maxRecDepth 4096

open Poliolimnas
def Trigger (f : Mat) (q r : Cube) := ∀ i j, f i j=0 →
    (∀ k, 2≤q i j k) ∨ (∀ k, 2≤r i j k)

theorem panel_cell (v : Nat) (r s : Ltr → Nat)
    (z : v=0 → (∀ k, 2≤r k) ∨ (∀ k, 2≤s k)) :
    8+4*(v/2)≤2*(v%2)+6*v+8*line r+8*line s := by
  by_cases t : v=0
  · rcases z t with x|x
    · rw [marked r x];omega
    rw [marked s x];omega
  omega

theorem panel (f : Mat) (q r : Cube) (z : Trigger f q r) :
    72+4*halfPart f ≤ fee f q+fee f r := by
  have h := sq_le (fun i j => panel_cell (f i j) (q i j) (r i j) (z i j))
  simp only [sq_add,sq_mul] at h
  have g : sq (fun _ _ => 8)=72 := rfl
  rw [g] at h
  unfold fee halfPart oddPart
  omega

def Triple (p : Ltr → Nat) (f g h : Mat) := ∀ i, p i=0 →
    (∀ j, 2≤f i j) ∨ (∀ j, 2≤g i j) ∨ (∀ j, 2≤h i j)

theorem half3 (f : Ltr → Nat) (s : ∀ i, 2≤f i) : 3≤tri (fun i => f i/2) := by
  have := s 0;have := s 1;have := s 2
  simp only [tri];omega

theorem triple_row (p : Nat) (f g h : Ltr → Nat)
    (z : p=0 → (∀ j, 2≤f j) ∨ (∀ j, 2≤g j) ∨ (∀ j, 2≤h j)) :
    3≤3*p+tri (fun i => f i/2)+tri (fun i => g i/2)+tri (fun i => h i/2) := by
  by_cases e : p=0
  · rcases z e with t|t|t <;> have := half3 _ t <;> omega
  omega

theorem triple (p : Ltr → Nat) (f g h : Mat) (z : Triple p f g h) :
    9≤3*tri p + halfPart f + halfPart g + halfPart h := by
  have w := le3 (fun i => triple_row (p i) (f i) (g i) (h i) (z i))
  simp only [add3,mul3] at w
  exact w

def rev (f : Mat) : Mat := fun i j => f j i

theorem reverse_half (f : Mat) : halfPart (rev f)=halfPart f :=
  sq_flip (fun i j => f i j/2)

end Ternary.Baldibis
