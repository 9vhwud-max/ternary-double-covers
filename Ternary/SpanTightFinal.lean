import Ternary.SpanTightRound
/-! Global transfer after directional rigidity and the two-axis discount. -/
namespace Ternary.Active.Refine.Foot.Offset.SpanT
open Chart Lower Corner Cascade Toll Toll.Contact RG
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

open High HubTight RingTight

private theorem rates {Z E J S B G q M : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (t : 24*S + 12*J + E ≤ 10*q)
    (u : 240*S + 180*J + 300*G + 50*B ≤ 50*q + 7*E)
    (ge : G≠1)
    (short : E<20 → J=0 → 38*Z+440 ≤ 9720+55*E)
    (mid : q=5 → S=1 → J=0 → B=0 → Z≤245)
    (area : J=0 → B=0 → G=0 → q=8 ∨ q=11 → S≤3 → E≤38 → Z≤272)
    (count : 10*M ≤ E)
    (plain : 90*S+60*J+20*B+120*G ≤ 20*q+40*M)
    (bonus : J=0 → M≤2 → 90*S+20*B+120*G ≤ 20*q+10*M)
    (first : q=1 → 1≤B ∧ (B=1 → Z≤240))
    (second : q=2 → B=0 → Z≤200)
    (nogap : S=1 → E<20 → J=0 → B=0 → q≠4) :
    2*Z + 576*S + 106*G ≤ 214*q + 266*B := by
  have a : 300*G+408*S+264*J+50*B ≤ 120*q := by omega
  by_cases e : q=1
  · have := first e
    by_cases a : B=1
    · have := this.2 a;omega
    omega
  by_cases e2 : q=2
  · by_cases b : B=0
    · have := second e2 b;omega
    omega
  by_cases large : 15 ≤ q
  · clear first second bonus nogap area mid;omega
  clear first second
  by_cases z : S=0
  · clear bonus nogap area mid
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
    clear nogap bonus area
    by_cases five : q=5
    · have j : J=0 := by omega
      by_cases b : B=0
      · have := mid five one j b;omega
      omega
    omega
  clear nogap mid
  by_cases two : S=2
  · by_cases seven : q=7
    · have := bonus (by omega) (by omega);omega
    by_cases eight : q=8
    · by_cases b : B=0
      · have := area (by omega) b (by omega) (Or.inl eight) (by omega) (by omega)
        omega
      omega
    omega
  clear bonus
  by_cases three : S=3
  · by_cases eleven : q=11
    · by_cases b : B=0
      · have := area (by omega) b (by omega) (Or.inr eleven) (by omega) (by omega)
        omega
      omega
    omega
  have : S=4 := by omega
  have : q=14 := by omega
  omega

private theorem round {P Z k : Nat} (e : 6*P=5*Z+2) (low : Z<260)
    (hk : Z=5*k) (ne : Z≠230) : Z≤200 := by omega

private theorem mid_aux {P Z : Nat} (e : 6*P=5*Z+5) (low : Z≤260)
    (c : Z≤5*((2*Z+4)/10)) : Z≤245 := by
  rcases (show Z≤245 ∨ Z=251 ∨ Z=257 by clear c;omega) with a|a|a
  · exact a
  · rw [a] at c;contradiction
  rw [a] at c;contradiction

private theorem arith {Z E P J S B V N U M : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (small : E < 20 → J=0 → 38*Z + 440 ≤ 9720 + 55*E)
    (clean : S=0 → J=0 → B=0 → 12 ≤ E)
    (res : 60*V + 24*S + 12*J + E ≤ 60*N + 10*Z + 10*B)
    (sp : 250*Z + 240*S + 180*J ≤ 300*P + 7*E)
    (tight : J=0 → B=0 → 10*P + 13*U ≤ 1620 + 15*Z + 5*S)
    (waste : 7*Z ≤ 7*U + E)
    (even : J=0 → 3≤Z → 12*P ≤ 10*Z+4 → ∃ u, Z=5*u)
    (ex : J=0 → B=0 → Z=230 → P=192 → False)
    (rl : J=0 → 12*P≤10*Z+6*S+4 → Z≤5*((2*Z+4)/10))
    (fees : 10*M ≤ E ∧ 100*Z+90*S+60*J ≤ 120*P+40*M ∧
      (J=0 → M≤2 → 100*Z+90*S ≤ 120*P+10*M))
    (nogap : J=0 → B=0 → E<20 → S=1 → 50*Z+40 < 60*P)
    (part : Z+P=V) (ev : N%2=0) (wt : 2*P ≤ N) :
    1072*V + 576*S ≤ 1178*N + 480*B := by
  let q := 6*N + Z + B - 6*V
  let G := N-2*P
  have eq : q + 6*V = 6*N+Z+B := by unfold q; omega
  have t : 24*S + 12*J + E ≤ 10*q := by omega
  have u : 240*S + 180*J + 300*G + 50*B ≤ 50*q + 7*E := by unfold G; omega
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
  have r : q=2 → B=0 → Z≤200 := by
    intro h b
    have := tight (by omega) b
    have e : 6*P = 5*Z + 2 := by omega
    have d : Z≤U+2 := by omega
    have s : S=0 := by omega
    have low : Z<260 := by omega
    by_cases v : 3≤Z
    · obtain ⟨k,hk⟩ := even (by omega) v (by omega)
      exact round e low hk (fun z => ex (by omega) b z (by omega))
    omega
  have f (s : S=1) (e : E<20) (j : J=0) (b : B=0) : q≠4 := by
    have := nogap j b e s; omega
  have g : G≠1 := by unfold G;omega
  have a := rates lo both t u g small (by
    intro five one j b
    have := tight j b
    have d : Z≤U+3 := by omega
    have e : 6*P=5*Z+5 := by omega
    exact mid_aux e (by omega) (rl j (by omega))) (by
    intro j b zero q0 ss ee
    have := tight j b
    omega) fees.1 (by omega) (by
    intro j m
    have := fees.2.2 j m
    omega) p r f
  unfold G at a
  omega

theorem island (h : Double L) (w : Five L) (s : Island L K a i) :
    1072*census 1 1 K + 576*subtotal K (single L) ≤
      1178*subtotal K (count L) + 480*subtotal K (lateHole L) := by
  refine arith (local_min h w s) (global_cap h w s) ?_ ?_ (residual h w s)
    (mixed_reserve h w s) (RingTight.area h w s) (RingTight.waste h s) (equal_counts h w s) (exclude h w s) (rounded h w s) (RingTight.tariffs h w s) (gap h w s) ?_ ?_ ?_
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


/-- Under the cap-five hypothesis, the factor 192/211 is replaced by
536/589. No independent-block assumption is made. -/
theorem ratio (h : Double L) (w : Five L) : 536*2^d < 589*L.length := by
  have p := sum_rate h w (A:=1072) (C:=1178) 576 480 (by decide) (by decide)
    (fun _ _ _ s => SpanT.island h w s)
  have q : ∀ n, 536*2^d ≠ 589*n := by
    clear p
    suffices ∀ m k, 536*2^m ≠ 589*k from this d
    intro m;induction m with
    | zero => intro k;omega
    | succ m ih =>
      intro k;rw [Nat.pow_succ];intro e
      exact ih (k/2) (by omega)
  have := q L.length;omega

end Ternary.Active.Refine.Foot.Offset.SpanT
