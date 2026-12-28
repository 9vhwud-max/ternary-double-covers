import Ternary.RosefinchStrict

/-! All individually even groups of size through nine meet the test. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

theorem small_table : ∀ n : Fin 10,
    MintDual.basic n.val≤16*n.val ∧
    (16*n.val≤MintDual.basic n.val → n.val=0 ∨ n.val=9) := by decide +kernel

theorem nine_ready (p : Even L) (s : L.length≤9) : ReadyGroup L := by
  have t := Nova.rate j (at_point p) (show L.length≤14 by omega)
  obtain ⟨a,r⟩ := small_table ⟨L.length,by omega⟩
  change MintDual.basic L.length ≤ 16*L.length at a
  change 16*L.length≤MintDual.basic L.length → L.length=0 ∨ L.length=9 at r
  have y := Nat.mul_le_mul_left (2^j) a
  rw [Nat.mul_left_comm] at y
  have e := NovaCover.dominates L
  refine ⟨by omega,fun g => ?_⟩
  have w : 2^j*L.length≤NovaCover.weight L := by omega
  have z : 2^j*(16*L.length)≤2^j*MintDual.basic L.length := by
    rw [Nat.mul_left_comm]
    omega
  rcases r (Nat.le_of_mul_le_mul_left z (Nat.two_pow_pos _)) with h|h
  · have := List.length_eq_zero_iff.mp h
    subst L
    exact fun _ => .inl (by simp)
  cases j with
  | zero => exact fun i => Fin.elim0 i
  | succ j =>
    rw [h,Nat.mul_comm] at w
    intro i
    rcases OpalNine.shape (at_point p) h w i with ⟨_,q⟩|⟨_,q⟩
    · left;intro b m;obtain ⟨v,tv⟩ := q b m
      rw [tv];rfl
    exact .inr q

/-- An arbitrary number of groups of size at most nine, with no pattern
restriction, incurs a strict surcharge as soon as one is present. -/
theorem nine (h : DawnMix.Mixed A.flatten M) (g : Solid A)
    (s : ∀ L∈A, L.length≤9) (x : A.flatten≠[]) :
    2^j+1 ≤ A.flatten.length+M.length :=
  strict h g (fun L m => nine_ready (g L m) (s L m)) x

end Ternary.Rosefinch
