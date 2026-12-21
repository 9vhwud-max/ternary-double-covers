import Ternary.CylinderCore

namespace Ternary.Active.Refine.Foot.Offset.Free.Cylinder
open Lower Chart SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}

open Dual

def Fan (L : List (Box d)) (p : Pair d) :=
  ∃ x, Seen L p x ∧ Hard L x ∧ Cross.due L x = 16 ∧
    ∀ i, bit L x i ≠ 0 →
      ∃ e, e ≠ p.1 ∧ e ≠ p.2 ∧ e ∈ atPoint L (flip p.1 x i) ∧
        e ∈ atPoint L (flip p.2 x i) ∧
        10 ≤ pairs p.1 + pairs p.2 ∧ 10 ≤ pairs p.1 + pairs e ∧
        10 ≤ pairs p.2 + pairs e ∧ 15 ≤ pairs p.1 + pairs p.2 + pairs e

theorem fan {p : Pair d} (cov : Double L) (s : Seen L p x) (u : Hard L x) :
    Fan L p := by
  refine ⟨x,s,u,no_return u,?_⟩
  intro i f
  have high (b : Box d) : 3 ≤ deg L (flip b x i) := by
    have a : axis x i ≠ none := by
      intro q; obtain ⟨_,z,_⟩ := Orbit.cert f
      rw [←q,put_back] at z; have := u.1; omega
    unfold Chart.flip
    cases w : axis x i with
    | none => contradiction
    | some c => cases axis b i <;> exact u.2.2 i f _
  have q : atPoint L x = [p.1,p.2] := by
    obtain ⟨T,e,m⟩ := s.1
    have n := u.1
    rw [←point_size,e,List.length_cons] at n
    obtain ⟨z,g⟩ := List.length_eq_one_iff.mp (show T.length = 1 by omega)
    subst T; simp at m; rw [e,m]
  obtain ⟨b,c⟩ := first_mem s.1
  obtain ⟨e,h,k,a,g⟩ := Cross.common_third cov b c f
  have := Cross.three_slots cov q f
  have := Cross.crossed cov q f a g
  have := u.2.1; have := high p.1; have := high p.2
  exact ⟨e,h,k,a,g,by omega,by omega,by omega,by omega⟩

theorem charge (cov : Double L) {C : List (Pair d)}
    (idx : ∀ p, Fan L p → p ∈ C) :
    2 * census 1 1 (toll L) ≤ 2^d * C.length := by
  have point (x : Window d) : toll L x ≤ 8 * total C (billAt L x) := by
    unfold toll; split
    · rename_i h; rw [←no_return h]
      exact Cross.via_pairs cov (by rw [no_return h]; decide)
        (fun p a => idx p (fan cov a h))
    exact Nat.zero_le _
  have a := census_mono 1 1 point
  rw [census_mul,Cross.summed] at a
  have t : total C (slot L) ≤ total C (fun _ => 1) := by
    apply total_le; intro p _; unfold slot; split <;> omega
  rw [total_const,Nat.one_mul] at t
  have := Nat.mul_le_mul_left (2^d) t
  have g := Cross.cap L C
  rw [Nat.mul_add] at g; omega

theorem many (r : Nat) :
    ∃ C : List (Pair (5+r)), C.Nodup ∧ (∀ b c, (b,c) ∈ C → (c,b) ∉ C) ∧
      2^r ≤ C.length ∧ ∀ p ∈ C, Cross.Residual (tower r) p ∧ Fan (tower r) p := by
  obtain ⟨D,_,m,q⟩ := Cross.extract (tower r)
  obtain ⟨C,n,_,v⟩ := once (Fan (tower r)) D
  have g (p) : Fan (tower r) p → Cross.Residual (tower r) p := by
    rintro ⟨x,s,_,a,_⟩; exact ⟨x,s,by omega⟩
  refine ⟨C,n,fun b c t u => q b c ((v _).mp t).1 ((v _).mp u).1,?_,
    fun p t => ⟨(m _).mp ((v _).mp t).1,((v _).mp t).2⟩⟩
  have a := charge (cover r) (C:=C) (fun p h => (v p).mpr ⟨(m p).mpr (g p h),h⟩)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (5+r))
  rw [Nat.pow_add] at a ⊢
  rw [Nat.mul_assoc,←Nat.mul_pow,show 2*2=4 by decide]
  have := hard_debt r; omega

end Ternary.Active.Refine.Foot.Offset.Free.Cylinder
