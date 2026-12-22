import Ternary.HaloLine

/-! The second charge: an odd ordinary projection needs three marks. -/
namespace Ternary.Halo
open Lower Chart DawnMix EmberPattern FlarePick
set_option maxHeartbeats 2400000
variable {α : Type} {A M : List α} {u v w : α → Side} {m : α → Nat}

theorem mirror (h : fits A M u v w m) : fits A M w v u m := by
  have t (L : List α) (i j k : I) : arr L w v u m i j k = arr L u v w m k j i := by
    unfold arr; apply congrArg (total L);funext b;ac_rfl
  intro i j k;rw [t,t];exact h _ _ _

theorem swaps (L : List α) (u v w : α → Side) (m : α → Nat) :
    charge L u v w m = charge L u w v m ∧
    planeBill L u v w m = planeBill L w v u m := by
  have t (j k) : z L u v w m j k = z L u w v m k j := by
    have r : raw L u v w m j k = raw L u w v m k j := by
      unfold raw; apply congrArg (total L);funext b;ac_rfl
    unfold z;rw [r]
  constructor
  · simp only [charge,tri,t];omega
  unfold planeBill r;apply congrArg (total L);funext b;ac_rfl

theorem unitSize (L : List α) (u v w : α → Side) (m : α → Nat) (j : I) :
    unit L u v m j ≤ FlarePick.row L u v w m j ∧
    ∀ k, lineVal L u v w m j k ≤ unit L u v m j := by
  induction L with
  | nil => exact ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩
  | cons b L ih =>
    constructor
    · have a := ih.1
      have t := Nat.mul_le_mul_left ((2-size (u b))*(v b).hit j*(m b%2))
        (show 1 ≤ size (w b) by have := Flare.sizes (w b);omega)
      simp only [unit,FlarePick.row,tri,lineVal,total_cons,size] at a t ⊢
      grind
    intro k
    simp only [unit,lineVal,total_cons]
    apply Nat.add_le_add _ (ih.2 k)
    have t (s : Side) (k : I) : s.hit k = 0 ∨ s.hit k = 1 := by
      cases s with
      | one i | omitOne i => revert i k;decide
    rcases t (w b) k with e|e <;> simp [e]

theorem neverOne (h : fits A M u v w m) (j : I) : unit A u v m j ≠ 1 := by
  intro n
  have e (k) : lineVal A u v w m j k = 0 := by
    have := (unitSize A u v w m j).2 k
    have := (line h j k).2.1
    omega
  have := (unitSize A u v w m j).1
  simp only [FlarePick.row,tri,e] at this
  omega

theorem layer (h : fits A M u v w m) (j : I) :
    3 ≤ 3*shadow M u v w m j + unit A w v m j + 3*tri (z A u v w m j) := by
  have a := (line h j 0).1;have b := (line h j 1).1;have c := (line h j 2).1
  have := neverOne (mirror h) j
  have s := shadowMod M u v w m j
  have r := rowTotal A v w m j
  simp only [FlarePick.row,tri] at *
  omega

theorem slab (h : fits A M u v w m) :
    9 ≤ 3*planeBill M u v w m + 2*single A w m + 3*charge A u v w m ∧
    54 ≤ 2*dual A v w m + bill A u v w m + 6*bill M u v w m + 6*charge A u v w m := by
  have first := layer h 0;have second := layer h 1;have third := layer h 2
  have r (j : I) : 18 ≤ 2*tri (marks A v w m j) + FlarePick.row A u v w m j +
      6*FlarePick.row M u v w m j + 6*tri (z A u v w m j) := by
    have := (line h j 0).2.2;have := (line h j 1).2.2;have := (line h j 2).2.2
    simp only [FlarePick.row,tri];omega
  have := r 0;have := r 1;have := r 2
  have := both A v w m
  have := sums M u v w m
  have := (sums A u v w m).1
  simp only [charge,tri] at *
  omega

end Ternary.Halo
