import Ternary.VaultTightRate
namespace Ternary.Active.Refine.Foot.Offset.VaultT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

open HubTight

private theorem arith {Z E P J S B V N U M : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (small : E < 20 → J=0 → 38*Z + 440 ≤ 9720 + 55*E)
    (res : 60*V + 24*S + 12*J + E ≤ 60*N + 10*Z + 10*B)
    (tight : J=0 → B=0 → 10*P + 13*U ≤ 1620 + 15*Z + 5*S)
    (waste : 7*Z ≤ 7*U + E)
    (ten : J=0 → 4≤Z → 12*P≤10*Z+6*S+6 → ∃ n, Z=10*n)
    (low : J=0 → B=0 ∨ E≤11 ∧ S=0 → Z≤240 → 6*P≤5*Z+2 → Z<170)
    (mixed : 10*Z+8*J+6*S ≤ 12*P)
    (fees : 10*M ≤ E ∧ 100*Z+90*S+60*J ≤ 120*P+40*M ∧
      (J=0 → M≤2 → 100*Z+90*S ≤ 120*P+10*M))
    (nogap : J=0 → B=0 → E<20 → S=1 → 50*Z+40 < 60*P)
    (part : Z+P=V) (wt : 2*P ≤ N) :
    1554*V + 720*S ≤ 1707*N + 600*B := by
  let q := 6*N + Z + B - 6*V
  let G := N-2*P
  have eq : q + 6*V = 6*N+Z+B := by unfold q; omega
  have t : 24*S + 12*J + E ≤ 10*q := by omega
  have base : q + 5*Z=6*P+6*G+B := by unfold G;omega
  have a := rates lo both t small mixed base ten low tight waste fees.1 nogap (by
    intro j m
    have := fees.2.2 j m
    omega)
  unfold G at a
  omega

theorem island (h : Double L) (w : Five L) (s : Island L K a i) :
    1554*census 1 1 K + 720*subtotal K (single L) ≤
      1707*subtotal K (count L) + 600*subtotal K (lateHole L) := by
  refine arith (local_min h w s) (global_cap h w s) ?_ (residual h w s)
    (RingTight.area h w s) (RingTight.waste h s) (tenth6 h w s)
    (small170 h w s) (mixed h w s) (RingTight.tariffs h w s) (gap h w s) ?_ ?_
  · exact High.short h w s
  · unfold subtotal
    rw [←census_add]
    apply congrArg (census 1 1)
    funext x
    unfold occupied emptyAt; split <;> simp
  unfold subtotal
  rw [←census_mul]
  apply census_mono
  intro x
  have t : count L x % 4 + 2*carry L x = 2 := carry_formula h x
  rw [Nat.mul_left_comm 2]
  apply Nat.mul_le_mul_left
  unfold occupied; split <;> omega


/-- Under the cap-five hypothesis, the factor 152/167 is replaced by
518/569. No independent-block assumption is made. -/
theorem ratio (h : Double L) (w : Five L) : 518*2^d < 569*L.length := by
  have p := sum_rate h w (A:=1554) (C:=1707) 720 600 (by decide) (by decide)
    (fun _ _ _ s => VaultT.island h w s)
  have q : ∀ n, 518*2^d ≠ 569*n := by
    clear p
    suffices ∀ m k, 518*2^m ≠ 569*k from this d
    intro m;induction m with
    | zero => intro k;omega
    | succ m ih =>
      intro k;rw [Nat.pow_succ];intro e
      exact ih (k/2) (by omega)
  have := q L.length;omega

end Ternary.Active.Refine.Foot.Offset.VaultT
