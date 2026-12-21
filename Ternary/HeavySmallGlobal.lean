import Ternary.HeavySmall

namespace Ternary.Active.Refine.Foot.Offset.Free.Repay
open Lower Chart SupportCode Carrier Dual Cross
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d} {b c : Box d}
  {C : List (Pair d)}


theorem triple (cov : Double L) (q : atPoint L x = [b,c]) (u : deg L x = 2)
    (p : pairs b = 3) (v : pairs c = 3) : 4 ≤ back L x := by
  have a : b ∈ atPoint L x := by simp [q]
  have g : c ∈ atPoint L x := by simp [q]
  have r : 2 * deg L x ≤ Cross.get L b x + Cross.get L c x := by
    unfold deg Cross.get
    rw [←sumI_mul,←sumI_add]
    apply sumI_mono; intro i
    by_cases z : bit L x i = 0
    · simp [z]
    rw [←Nat.mul_add,Nat.mul_comm 2]
    apply Nat.mul_le_mul_left
    have h := Cross.three_slots cov q z
    apply Cross.ordinary cov a g z (by omega) (by omega)
    omega
  have n : count L x = 2 := by rw [←point_size,q]; rfl
  have k : ¬Tight L x := by
    rintro ⟨_,b',c',s,t,_⟩
    rw [q] at s; simp only [List.cons.injEq] at s
    rw [←s.1] at t; omega
  simp only [back,ite_eq_right k,inbound,q,total_cons,total_nil]; omega

theorem retained (cov : Double L) :
    mids L + census 1 1 (heavy L) ≤ fund L := by
  unfold mids fund
  rw [←census_add]
  apply census_mono; intro y
  have q : Cross.extra L y ≤ back L y := by
    unfold Cross.extra; split
    · next t =>
      obtain ⟨v,b,c,u,r⟩ := t
      have h := Cross.receipt cov u (.inr ⟨by omega,by omega⟩)
      have n : count L y = 2 := by rw [←point_size,u]; rfl
      have k : ¬Tight L y := fun m => by have := m.1; omega
      simp only [back,ite_eq_right k,inbound,u,total_cons,total_nil]; omega
    exact Nat.zero_le _
  omega

noncomputable def amount (L : List (Box d)) :=
  4 * (2^d * total L rate) +
   max (2 * (2^d * doubles L) + fund L) (4 * Boost.gain L + Spare.bank L)

theorem clearing (cov : Double L) (idx : Index L C) :
    8 * total C (Free.volume L) + amount L ≤ 4 * Free.credit L C + Cross.bill L := by
  have := reserve cov
  have := Spare.reserve cov
  have := conservation cov idx
  unfold amount; omega

theorem paid (cov : Double L) (idx : Index L C) (h : Cross.bill L ≤ amount L) :
    2 * total C (Free.volume L) ≤ Free.credit L C ∧ 2^d ≤ L.length := by
  have := clearing cov idx
  exact ⟨by omega,(Free.compensated cov idx (by omega)).1⟩

theorem required (cov : Double L) (small : L.length ≤ 2^d) (idx : Cross.Lists L C) :
    2^d * (96 * (2^d-L.length)) + 4 * amount L ≤ 2^d * (C.length + total C (slot L)) := by
  have := reserve cov
  have := Spare.reserve cov
  have := Cross.cap L C
  have := Cross.budget cov idx
  have a := Nat.mul_le_mul_left (2^d) small
  rw [←Nat.mul_pow,show 2*2=4 by decide] at a
  rw [Nat.mul_left_comm (2^d) 96,Nat.mul_sub,←Nat.mul_pow,show 2*2=4 by decide]
  unfold amount; omega

end Ternary.Active.Refine.Foot.Offset.Free.Repay
