import Ternary.WaxwingFour

/-! The three overlaps together cost at least five units in the last place. -/
namespace Ternary.Waxwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A B P : List (Box d)} {a b c : Box d}
variable {α : Type} {T k : Nat} {U V : List α} {r : α → α → Nat} {x y z : α}

theorem choose_minimum {A B C : Nat} (a : Dyadic T A) (b : Dyadic T B)
    (c : Dyadic T C) (r : T≤2^k*A) (s : T≤2^k*B) (t : T≤2^k*C)
    (h : 2^k*(A+B+C)<5*T) :
    (2^k*A=T ∧ 2^k*B=T ∧ 2^k*C≤2*T) ∨
    (2^k*A=T ∧ 2^k*C=T ∧ 2^k*B≤2*T) ∨
    (2^k*B=T ∧ 2^k*C=T ∧ 2^k*A≤2*T) := by
  simp only [Nat.mul_add] at h
  have z (u : Nat) (p : Dyadic T u) : T<2^k*u →
      2*T≤2^k*u := gap (by omega) p
  have f (u : Nat) (p : Dyadic T u) : 2*T<2^k*u → 4*T≤2^k*u := by
    intro hh
    cases k with
    | zero =>
      obtain ⟨j,q⟩ := p
      have w := Nat.mul_le_mul_right u (Nat.two_pow_pos j)
      rw [Nat.one_mul] at w;rw [Nat.pow_zero,Nat.one_mul] at hh;omega
    | succ k =>
      rw [Nat.pow_succ,Nat.mul_right_comm] at hh ⊢
      have := gap (k:=k) (by omega) p (by omega)
      omega
  have := z A a;have := z B b;have := z C c
  have := f A a;have := f B b;have := f C c
  omega

theorem triple (p : Frame T r (x::y::z::V)) (s : V.length+1=k)
    (l : 4≤k) : 5*T≤2^k*(r x y+r x z+r y z) := by
  apply Nat.le_of_not_gt;intro h
  obtain ⟨a,b,c⟩ := entry3 p s
  have e : x∈x::y::z::V := by simp
  have f : y∈x::y::z::V := by simp
  have g : z∈x::y::z::V := by simp
  rcases choose_minimum (p.unit _ e _ f) (p.unit _ e _ g) (p.unit _ f _ g) a b c h with
    ⟨u,v,q⟩|⟨u,v,q⟩|⟨u,v,q⟩
  · exact forbid p s l u v q
  · rw [p.flip x y] at u
    exact forbid (permute p (List.Perm.swap y x _)) s l u v q
  rw [p.flip x z] at u
  rw [p.flip y z] at v
  exact forbid (permute p ((List.Perm.cons x (List.Perm.swap z y V)).trans
    (List.Perm.swap z x _))) s l u v q

end Ternary.Waxwing
