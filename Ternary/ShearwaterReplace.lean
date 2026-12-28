import Ternary.RosefinchZero

/-! Price reductions preserving a partial double rather than a full cover. -/
namespace Ternary.Shearwater
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


/-- The smaller ordinary list may use additional masks for part of
its original footprint. No covering assertion outside it is needed. -/
theorem replacement {B P : List (Box d)}
    (r : ∀ t, tally A t=tally B t+2*tally P t) :
    CometCore.weight A≤CometCore.weight B+2^d*P.length := by
  have x (w : Window d) :
      bit A w≤bit B w+total P (Fulmar.mark w) := by
    have h:=congrArg (mass w) (funext r)
    rw [mass_add,mass_mul,mass_tally,mass_tally,mass_tally] at h
    have t : total P (vol w)%2 ≤ total P (Fulmar.mark w) := by
      clear h r
      induction P with
      | nil => exact Nat.le_refl _
      | cons p P ih =>
        rw [total_cons,total_cons,Nat.add_mod]
        unfold Fulmar.mark at *
        omega
    unfold bit;omega
  have s:=census_mono 1 1 x
  rw [census_add,census_total] at s
  simp only [Fulmar.mark,Fulmar.unit_marks,total_const] at s
  exact s

def Heavy (A : List (Box d)) :=
  Twice A ∧ A.length≤12 ∧ 2^d*A.length≤CometCore.weight A

theorem smaller (h : Heavy A) (B P : List (Box d))
    (l : B.length+P.length<A.length)
    (r : ∀ t, tally A t=tally B t+2*tally P t) : False := by
  obtain ⟨p,s,g⟩ := h
  have a := replacement r
  have v := Nova.rate d (A:=B) (fun x => by have := p x;have := r x;omega) (by omega)
  have b : MintDual.basic B.length < 16*(B.length+1) :=
    (by decide +kernel : ∀ t : Fin 12, MintDual.basic t.val<16*(t.val+1))
      ⟨B.length,by omega⟩
  have m := Nat.mul_lt_mul_of_pos_left b (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm (2^d) 16] at m
  have y := Nat.mul_le_mul_left (2^d) (show B.length+1+P.length≤A.length by omega)
  rw [Nat.mul_add] at y
  have := NovaCover.dominates B
  omega

end Ternary.Shearwater
