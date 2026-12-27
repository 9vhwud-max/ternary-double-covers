import Ternary.YelkouanBudget

namespace Ternary.Yelkouan
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Hornbill Skua Dotterel Hoatzin
open Jacana
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}

/-! An unbalanced four-mark entry on an eligible line needs another entry of half-count at least three. -/

section
def excessMass (L : List (Box d)) (v : Window d) := halfAt L v-2

def surcharge (L : List (Box d)) (v : Window d) (i : Fin d) :=
  if halfAt L v=2 ∧ 6≤loadAt L v i ∧ litLine (fun a => halfAt L (child v i a))=1
  then 1 else 0

theorem small_row (a b c : Nat) :
    (if a=2 ∧ 6≤a+b+c ∧ (a=1 ∨ b=1 ∨ c=1) then 1 else 0)+
    (if b=2 ∧ 6≤a+b+c ∧ (a=1 ∨ b=1 ∨ c=1) then 1 else 0)+
    (if c=2 ∧ 6≤a+b+c ∧ (a=1 ∨ b=1 ∨ c=1) then 1 else 0)
      ≤ (a-2)+(b-2)+(c-2) := by
  split <;> split <;> split <;> omega

theorem extra_row (L : List (Box d)) (v : Window d) (i : Fin d) :
    lineSum i (fun w => surcharge L w i) v≤lineSum i (excessMass L) v := by
  have st (a : Ink) :
      (fun u => halfAt L (child (child v i a) i u))=(fun u => halfAt L (child v i u)) := by
    funext t; unfold child; rw [put_twice]
  unfold lineSum
  have test (f : Ink → Nat) : litLine f=1 ↔ f 0=1 ∨ f 1=1 ∨ f 2=1 := by
    unfold litLine; split <;> simp_all
  simp only [sum3,surcharge,steady,st,test,excessMass]
  unfold loadAt lineSum sum3
  exact small_row _ _ _

theorem align_cut (h : Cell L J v) (hi : i∈J) (hp : halfAt L v=2) :
    eligible L v i≤Xantus.balanced L v i+surcharge L v i := by
  by_cases he : 0<eligible L v i
  · obtain ⟨x,hx⟩ := h.letter i hi
    obtain ⟨hy,hw,hyw⟩ := Xantus.turn x
    have hc : child v i x=v := by
      have := (restored v i x hx).2
      unfold child at this ⊢
      rwa [put_twice] at this
    have hl : loadAt L v i=halfAt L v+halfAt L (child v i (x+1))+halfAt L (child v i (x+2)) := by
      unfold loadAt lineSum
      rw [shuffled _ (Ne.symm hy) (Ne.symm hw) hyw,hc]
    have hu : litLine (fun a => halfAt L (child v i a))=1 := by
      unfold eligible litLine at he; unfold litLine
      split <;> rename_i H <;> simp [H] at he ⊢
    obtain ⟨t,ht⟩ := lit_iff.mp hu
    have h3 : t=x ∨ t=x+1 ∨ t=x+2 := (by decide +kernel :
        ∀ x t : Fin 3, t=x ∨ t=x+1 ∨ t=x+2) x t
    have hs := h.parity hi
    simp only [eligible,off,Nat.mul_one,surcharge,hu] at he ⊢
    simp only [hp,true_and,and_true]
    simp only [Xantus.balanced,Xantus.gap,hx,Option.getD,Xantus.swing]
    rcases h3 with rfl|rfl|rfl
    · rw [hc] at ht; omega
    all_goals split <;> split <;> omega
  omega
end

/-! Three quarters for the first moment, up to the diameter and the unused mass. -/

section
def extras (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  total J (surcharge L v)

theorem fewer (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    total J (eligible L v)≤total J (off L v) := by
  apply total_le; intro i _
  unfold eligible litLine
  split <;> simp

theorem smaller (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    used L J v≤account L J v := by
  unfold used account held
  rw [total_scale]
  exact Nat.mul_le_mul_left _ (fewer L J v)

theorem smaller_square (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    squared L J v≤offSquare L J v :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fewer L J v) _)

theorem rate (h : Cell L J v) :
    4*used L J v≤3*account L J v+3*Xantus.drift L J v+
       4*extras L J v+J.length*excessMass L v := by
  have h1 := smaller L J v
  have he := heavy_first L J v
  by_cases hp : halfAt L v=2
  · have h4 : countAt L v=4 := by rw [twice h.exactCover,hp]
    have h2 := total_le J _ _ (fun _ hi => align_cut h hi hp)
    rw [total_plus] at h2
    change total J (eligible L v) ≤ total J (Xantus.balanced L v) + total J (surcharge L v) at h2
    have hb := Xantus.reserve h h4
    have hs : storm L v=1 := by rw [storm,h4]; decide
    unfold account held used extras
    rw [total_scale,hs,Nat.one_mul,Nat.one_mul]
    omega
  by_cases hm : halfAt L v≤1
  · have hs : storm L v=0 := by rw [storm_big h.exactCover]; simp [big,show ¬2≤halfAt L v by omega]
    simp [used,hs]
  have h3 : 1≤excessMass L v := by unfold excessMass; omega
  have hl : J.length≤J.length*excessMass L v := Nat.le_mul_of_pos_right _ h3
  have hs : storm L v=1 := by rw [storm_big h.exactCover]; exact big_eq (by omega)
  rw [hs,Nat.mul_one] at he
  omega

variable (P : Field L J)

theorem extra_limit :
    P.sum (extras L J)≤J.length*P.sum (excessMass L) := by
  have hu (i) (hi : i∈J) :
      P.sum (fun w => surcharge L w i)≤P.sum (excessMass L) := by
    have h := P.le fun w _ => extra_row L w i
    rw [P.shift i hi,P.shift i hi] at h
    omega
  have hx := total_le J _ _ hu
  rw [total_const,←P.swap,Nat.mul_comm] at hx
  exact hx

theorem reduced_moment :
    4*P.sum (used L J)≤3*P.sum (account L J)+3*P.sum (Xantus.drift L J)+
      5*J.length*P.sum (excessMass L) := by
  have ha := P.le (fun _ hv => rate hv)
  simp only [P.mul,P.add] at ha
  have := extra_limit P
  grind
end

end Ternary.Yelkouan
