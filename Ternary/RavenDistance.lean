import Ternary.RavenArcs

/-! A nearby partner among at most seven other occurrences. -/
namespace Ternary.Raven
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
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}

theorem face_bound (s t : Side) : 2^isPair s * Waxwing.common s t ≤
    2*2^(if s=t then isPair s else 0) := by
  cases s <;> cases t <;> rename_i u v <;> revert u v <;> decide +kernel

theorem link_bound (a b : Box d) :
    2^pairs a * Waxwing.link a b ≤ 2^d * 2^sumI (coincide a b) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have p : pairs a=isPair a.1+pairs a.2 := by
      rw [pairs];cases a.1 <;> simp [isPair,Nat.add_comm]
    have v : sumI (coincide a b)=(if a.1=b.1 then isPair a.1 else 0)+
        sumI (coincide a.2 b.2) := rfl
    have k := Nat.mul_le_mul (face_bound a.1 b.1) (ih a.2 b.2)
    rw [p,Waxwing.step,v,Nat.pow_succ,Nat.pow_add,Nat.pow_add]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans k (Nat.le_of_eq (by ac_rfl)))

theorem close_partner (p : Panel (a::A)) (t : Twice (a::A))
    (n : (a::A).length≤8) :
    ∃ b∈A, pairs a≤sumI (coincide a b)+2 := by
  have e := Waxwing.matched p t
  apply Classical.byContradiction;intro k
  have v (b) (m : b∈A) : 8*Waxwing.link a b≤2^d := by
    have y : sumI (coincide a b)+3 ≤ pairs a :=
      Nat.lt_of_not_ge (fun u => k ⟨b,m,u⟩)
    have z := Nat.pow_le_pow_right (show 0<2 by decide) y
    have r := Nat.le_trans (Nat.mul_le_mul_right (Waxwing.link a b) z) (link_bound a b)
    rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_comm (2^d)] at r
    exact Nat.le_of_mul_le_mul_left r (Nat.two_pow_pos _)
  have q := total_le A _ _ v
  rw [total_scale,total_const,e] at q
  have h : A.length≤7 := by rw [List.length_cons] at n;omega
  have := Nat.mul_le_mul_left (2^d) h
  have := Nat.two_pow_pos d
  omega

end Ternary.Raven
