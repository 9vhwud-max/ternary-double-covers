import Ternary.AuroraTightMixed
namespace Ternary.Active.Refine.Foot.Offset.AuroraT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

private theorem balance (C N : Fin d → Nat) (M Q : Fin d → Fin d → Nat) (Z P J S : Nat)
    (size : sumI C ≤ 5) (bit : ∀ k, C k ≤ 1)
    (off : ∀ j, C j=0 → N j=0)
    (symm : ∀ j k, M j k = M k j) (opp : ∀ j k, Q j k = Q k j)
    (dom : ∀ j k, M j k ≤ 2*N j * C k + 2*Q j k)
    (cnt : Z + J ≤ sumI N)
    (mix : 2*sumI (fun j => sumI (Q j)) + 6*Z + 4*J + 14*sumI N + 6*S ≤
      12*P + sumI (fun j => sumI (M j)))
    (big : 2 ≤ Z)
    (tight : 12*P ≤ 10*Z+8*J+6*S+2) : ∃ u, Z+J=5*u := by
  let D j k := 2*N j * C k + 2*Q j k - M j k
  let R j := sumI (D j)
  have refund (j k) : D j k + M j k = 2*N j * C k + 2*Q j k := Nat.sub_add_cancel (dom j k)
  have row (j) : R j + sumI (M j) = 2*sumI C *N j + 2*sumI (Q j) := by
    have t := congrArg sumI (funext (refund j))
    rw [sumI_add,sumI_add,sumI_mul,sumI_mul,Nat.mul_right_comm] at t;exact t
  have q := congrArg sumI (funext row)
  rw [sumI_add,sumI_add,sumI_mul,sumI_mul] at q
  have b := Nat.mul_le_mul_right (sumI N) (show 2*sumI C ≤ 10 by omega)
  have five : sumI C=5 := by
    by_cases e : sumI C ≤ 4
    · have v := Nat.mul_le_mul_right (sumI N) (show 2*sumI C ≤ 8 by omega)
      omega
    omega
  have ct : sumI N=Z+J := by omega
  have low : sumI R≤2 := by omega
  have band (k) (v : C k=1) : 2*sumI N ≤ 10*N k+2 ∧ 10*N k ≤ 2*sumI N+2 := by
    have up (j) : 2*N j ≤ R j + 2*N k * C j := by
      have a := dom k j; rw [symm k j,opp k j] at a
      have a0 := refund j k; rw [v,Nat.mul_one] at a0
      have : D j k ≤ R j := sumI_ge _ _
      omega
    have u := sumI_mono up
    rw [sumI_mul,sumI_add,sumI_mul,five] at u
    have dn (j) : M k j ≤ 2*N j + 2*Q k j := by
      have a := dom j k; rw [symm j k,opp j k,v,Nat.mul_one] at a
      exact a
    have r := sumI_mono dn
    rw [sumI_add,sumI_mul,sumI_mul] at r
    have x := row k
    rw [five] at x
    have := sumI_ge R k
    omega
  obtain ⟨k,v⟩ : ∃ k, C k=1 := by
    apply Classical.byContradiction; intro no
    have z (j) : C j=0 := by have := bit j;have : C j ≠ 1 := fun e => no ⟨j,e⟩;omega
    rw [funext z,sumI_zero] at five;contradiction
  have eq (j) : N j=N k * C j := by
    by_cases e : C j=0
    · simp [off j e,e]
    have y : C j=1 := by have := bit j;omega
    rw [y,Nat.mul_one]
    have := band j y;have := band k v;omega
  have t := congrArg sumI (funext eq)
  rw [sumI_mul,ct,five] at t
  exact ⟨N k,by omega⟩

theorem fifth (h : Double L) (w : Five L) (s : Island L K a i)
    (big : 2 ≤ subtotal K (emptyAt L))
    (tight : 12*subtotal K (occupied L) ≤
      10*subtotal K (emptyAt L)+8*subtotal K (multiple L)+6*subtotal K (single L)+2) :
    ∃ u, subtotal K (emptyAt L)+subtotal K (multiple L)=5*u := by
  obtain ⟨cnt,b⟩ := mixed h w s
  refine balance (component L i) (lines L K) (meet L K) (joint L K) _ _ _ _
    (w i) (fun k => by unfold component;split <;> decide) ?_ (opposite h s) flip (cap s) cnt b big tight
  intro j z
  have e (x) : holeAt L K j x=0 := by
    by_cases n : K x=0
    · simp [holeAt,n]
    have p : ¬serves L j x := by
      intro g
      have r := (fixed_outside s.direction (s.connected x n)).2 j g
      have : component L i j=1 := ite_eq_left (same_component r.symm);omega
    simp [holeAt,vote,p]
  simp [lines,funext e,census_const]

end Ternary.Active.Refine.Foot.Offset.AuroraT
