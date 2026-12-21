import Ternary.RingTightFees
/-! Global transfer after directional rigidity and the two-axis discount. -/
namespace Ternary.Active.Refine.Foot.Offset.RingTight
open Chart Lower Corner Cascade Toll Toll.Contact RG
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

open High HubTight

private theorem rates {Z E J S B G q M : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (t : 24*S + 12*J + E ≤ 10*q)
    (u : 240*S + 300*G + 50*B ≤ 50*q + 7*E)
    (ge : G≠1)
    (short : E<20 → J=0 → 38*Z+440 ≤ 9720+55*E)
    (mid : q=5 → S=1 → J=0 → B=0 → Z≤280)
    (count : 10*M ≤ E)
    (plain : 90*S+60*J+20*B+120*G ≤ 20*q+40*M)
    (bonus : J=0 → M≤2 → 90*S+20*B+120*G ≤ 20*q+10*M)
    (first : q=1 → 1≤B ∧ (B=1 → Z≤240))
    (second : q=2 → B=0 → Z≤230)
    (nogap : S=1 → E<20 → J=0 → B=0 → q≠4) :
    2*Z + 576*S + 114*G ≤ 230*q + 250*B := by
  have a : 300*G+408*S+84*J+50*B ≤ 120*q := by omega
  by_cases e : q=1
  · have := first e
    by_cases a : B=1
    · have := this.2 a;omega
    omega
  by_cases e2 : q=2
  · by_cases b : B=0
    · have := second e2 b;omega
    omega
  by_cases large : 11 ≤ q
  · clear first second bonus nogap; omega
  clear first second
  by_cases z : S=0
  · clear bonus nogap
    by_cases small : q=3
    · have : G=0 := by omega
      omega
    omega
  by_cases one : S=1
  · by_cases four : q=4
    · by_cases b : B=0
      · exact False.elim (nogap one (by omega) (by omega) b four)
      have := short (by omega) (by omega)
      omega
    clear nogap bonus
    by_cases five : q=5
    · have j : J=0 := by omega
      by_cases b : B=0
      · have := mid five one j b;omega
      omega
    omega
  have two : S=2 := by omega
  by_cases seven : q=7
  · have := bonus (by omega) (by omega);omega
  clear nogap bonus;omega

private theorem round {P Z k : Nat} (e : 6*P=5*Z+2) (low : Z<260) (hk : Z=5*k) : Z≤230 := by omega

private theorem arith {Z E P J S B V N U M : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (small : E < 20 → J=0 → 38*Z + 440 ≤ 9720 + 55*E)
    (clean : S=0 → J=0 → B=0 → 12 ≤ E)
    (res : 60*V + 24*S + 12*J + E ≤ 60*N + 10*Z + 10*B)
    (sp : 250*Z + 240*S ≤ 300*P + 7*E)
    (tight : J=0 → B=0 → 10*P + 13*U ≤ 1620 + 15*Z + 5*S)
    (waste : 7*Z ≤ 7*U + E)
    (even : J=0 → 3≤Z → 12*P ≤ 10*Z+4 → ∃ u, Z=5*u)
    (fees : 10*M ≤ E ∧ 100*Z+90*S+60*J ≤ 120*P+40*M ∧
      (J=0 → M≤2 → 100*Z+90*S ≤ 120*P+10*M))
    (nogap : J=0 → B=0 → E<20 → S=1 → 50*Z+40 < 60*P)
    (part : Z+P=V) (ev : N%2=0) (wt : 2*P ≤ N) :
    1152*V + 576*S ≤ 1266*N + 480*B := by
  let q := 6*N + Z + B - 6*V
  let G := N-2*P
  have eq : q + 6*V = 6*N+Z+B := by unfold q; omega
  have t : 24*S + 12*J + E ≤ 10*q := by omega
  have u : 240*S + 300*G + 50*B ≤ 50*q + 7*E := by unfold G; omega
  have base : q + 5*Z=6*P+6*G+B := by unfold G;omega
  have p : q=1 → 1≤B ∧ (B=1 → Z≤240) := by
    intro h
    have c := clean (by omega) (by omega)
    have := small (by omega) (by omega)
    constructor
    · by_cases e : B=0
      · have := c e;omega
      omega
    intro b
    by_cases v : 3≤Z
    · obtain ⟨k,hk⟩ := even (by omega) v (by omega)
      omega
    omega
  have r : q=2 → B=0 → Z≤230 := by
    intro h b
    have := tight (by omega) b
    have e : 6*P = 5*Z + 2 := by omega
    have d : Z≤U+2 := by omega
    have s : S=0 := by omega
    have low : Z<260 := by omega
    by_cases v : 3≤Z
    · obtain ⟨k,hk⟩ := even (by omega) v (by omega)
      exact round e low hk
    omega
  have f (s : S=1) (e : E<20) (j : J=0) (b : B=0) : q≠4 := by
    have := nogap j b e s; omega
  have g : G≠1 := by unfold G;omega
  have a := rates lo both t u g small (by
    intro five one j b
    have := tight j b
    omega) fees.1 (by omega) (by
    intro j m
    have := fees.2.2 j m
    omega) p r f
  unfold G at a
  omega

theorem strong_island (h : Double L) (w : Five L) (s : Island L K a i) :
    1152*census 1 1 K + 576*subtotal K (single L) ≤
      1266*subtotal K (count L) + 480*subtotal K (lateHole L) := by
  refine arith (local_min h w s) (global_cap h w s) ?_ ?_ (residual h w s)
    (RP.single_reserve h w s) (RingTight.area h w s) (RingTight.waste h s) (equal_counts h w s) (tariffs h w s) (gap h w s) ?_ ?_ ?_
  · exact High.short h w s
  · intro a b c
    refine twelve h w s ?_
    unfold subtotal rebate lateHole at *
    simp only [Nat.mul_add,census_add]
    omega
  · unfold subtotal
    rw [←census_add]
    apply congrArg (census 1 1)
    funext x
    unfold occupied emptyAt; split <;> simp
  · let f (x) := K x * (count L x / 2)
    have one (x) : K x * count L x = 2*f x := by
      have t : count L x % 4 + 2*carry L x = 2 := carry_formula h x
      unfold f
      rw [Nat.mul_left_comm]
      exact congrArg (K x * ·) (by omega)
    rw [subtotal,funext one,census_mul];omega
  unfold subtotal
  rw [←census_mul]
  apply census_mono
  intro x
  have t : count L x % 4 + 2*carry L x = 2 := carry_formula h x
  rw [Nat.mul_left_comm 2]
  apply Nat.mul_le_mul_left
  unfold occupied; split <;> omega


/-- Under the cap-five hypothesis, the factor 434/477 is replaced by
192/211. No independent-block assumption is made. -/
theorem strong_ratio (h : Double L) (w : Five L) : 192*2^d < 211*L.length := by
  have p := sum_rate h w (A:=1152) (C:=1266) 576 480 (by decide) (by decide)
    (fun _ _ _ s => RingTight.strong_island h w s)
  have q : ∀ n, 192*2^d ≠ 211*n := by
    clear p
    suffices ∀ m k, 192*2^m ≠ 211*k from this d
    intro m;induction m with
    | zero => intro k;omega
    | succ m ih =>
      intro k;rw [Nat.pow_succ];intro e
      exact ih (k/2) (by omega)
  have := q L.length;omega

end Ternary.Active.Refine.Foot.Offset.RingTight
