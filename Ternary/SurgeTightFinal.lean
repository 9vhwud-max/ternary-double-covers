import Ternary.SurgeTightRate
namespace Ternary.Active.Refine.Foot.Offset.SurgeT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

open HubTight

private theorem arith {Z E P J S B V N U : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (res : 60*V + 24*S + 12*J + E ≤ 60*N + 10*Z + 10*B)
    (nosolo : 10*Z+8*J+6*S=12*P → J ≠ 1)
    (clean : 10*Z+8*J=12*P → J=0 → E≤29 → Z≤255)
    (rows : J=0 → 12*P≤10*Z+6*S+4 → 4*Z≤1080+E)
    (skip : J=0 → E<40 → 12*P≤10*Z+6*S+4 → Z≠260)
    (edge : J=0 → 12*P≤10*Z+8 → Z≠262)
    (noSingle : J=0 → 3≤Z → 12*P≤10*Z+6*S+2 → S=0)
    (short : E<20 → J=0 → 38*Z+440 ≤ 9720+55*E)
    (mix : 10*Z+8*J+6*S ≤ 12*P)
    (tenth : J=0 → 4≤Z → 12*P≤10*Z+6*S+6 → ∃ n, Z=10*n)
    (small : J=0 → B=0 ∨ E≤11 ∧ S=0 → Z≤240 → 6*P≤5*Z+2 → Z<120)
    (tight : J=0 → B=0 → 10*P + 13*U ≤ 1620 + 15*Z + 5*S)
    (waste : 7*Z ≤ 7*U + E)
    (part : Z+P=V) (wt : 2*P ≤ N) :
    2598*V + 1152*S ≤ 2853*N + 960*B := by
  let q := 6*N + Z + B - 6*V
  let G := N-2*P
  have eq : q + 6*V = 6*N+Z+B := by unfold q;omega
  have t : 24*S + 12*J + E ≤ 10*q := by omega
  have base : q + 5*Z=6*P+6*G+B := by unfold G;omega
  have a := rates lo both t nosolo clean rows skip edge noSingle short mix base tenth small tight waste
  unfold G at a
  omega

theorem island (h : Double L) (w : Five L) (s : Island L K a i) :
    2598*census 1 1 K + 1152*subtotal K (single L) ≤
      2853*subtotal K (count L) + 960*subtotal K (lateHole L) := by
  refine arith (local_min h w s) (global_cap h w s) (residual h w s) ?_ ?_ (PrismT.cap h w s)
    (skip h w s) (edge h w s) (noSingle h w s) (High.short h w s)
    (VaultT.mixed h w s) (VaultT.tenth6 h w s) (small120 h w s)
    (RingTight.area h w s) (RingTight.waste h s) ?_ ?_
  · exact fun e => SurgeT.Full.noSolo ⟨h,w,s,e⟩
  · exact fun e => PrismT.Tight.short ⟨h,w,s,e⟩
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


/-- Under the cap-five hypothesis, the factor 234/257 is replaced by
866/951. No independent-block assumption is made. -/
theorem ratio (h : Double L) (w : Five L) : 866*2^d < 951*L.length := by
  have p := sum_rate h w (A:=2598) (C:=2853) 1152 960 (by decide) (by decide)
    (fun _ _ _ s => SurgeT.island h w s)
  have q : ∀ n, 866*2^d ≠ 951*n := by
    clear p
    suffices ∀ m k, 866*2^m ≠ 951*k from this d
    intro m;induction m with
    | zero => intro k;omega
    | succ m ih =>
      intro k;rw [Nat.pow_succ];intro e
      exact ih (k/2) (by omega)
  have := q L.length;omega

end Ternary.Active.Refine.Foot.Offset.SurgeT
