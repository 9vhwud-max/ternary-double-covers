import Ternary.YellowlegGap

/-! Rademacher sums in difference form. -/
namespace Ternary.Yellowleg
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery Warbler Lapwing
variable {d : Nat} {α β : Type}

def signed (w : Nat → Nat) (d : Nat) : Field d :=
  fun x => (countBit w false x,countBit w true x)

theorem signed_step (w : Nat → Nat) (x : G d) :
    signed w (d+1) (false,x) = addB (signed w d x) (w d,0) ∧
    signed w (d+1) (true,x) = subB (signed w d x) (w d,0) := by
  simp [signed,countBit,monochrome,loadAt,addB,subB,Nat.add_comm]

theorem flipped (w : Nat → Nat) (x : G d) :
    signed w d (flipAll x) = ((signed w d x).2,(signed w d x).1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases x with ⟨i,x⟩
    cases i <;> simp [flipAll,(signed_step _ _).1,(signed_step _ _).2,ih,addB,subB]

theorem even_abs (w : Nat → Nat) (d : Nat) :
    Invariant (absF (signed w d)) := by
  intro x
  simp only [absF,flipped,gap]
  rw [Nat.add_comm]

theorem signed_total (w : Nat → Nat) (x : G d) :
    (signed w d x).1 + (signed w d x).2 = total (row d) w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have y : row (d+1) = d :: row d := by simp [row,axes,home,face]
    rw [y,total_cons,← ih x.2]
    rcases x with ⟨i,z⟩
    cases i <;> simp only [(signed_step _ _).1,(signed_step _ _).2,addB,subB] <;> omega

theorem second (w : Nat → Nat) (d : Nat) :
    level (signed w d) = 2^d * energy (row d) w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have y : row (d+1) = d :: row d := by simp [row,axes,home,face]
    have e : mag (w d,0) = w d * w d := by simp [mag,gap]
    unfold level at ih ⊢
    rw [fork,← total_plus]
    simp only [(signed_step _ _).1,(signed_step _ _).2,para,e,total_scale,total_plus,
      total_const,group_size,ih]
    simp only [y,energy,total_cons,Nat.pow_succ]
    grind

end Ternary.Yellowleg
