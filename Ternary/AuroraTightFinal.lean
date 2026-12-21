import Ternary.AuroraTightOdd
import Ternary.AuroraTightFifth
import Ternary.AuroraTightSolo
import Ternary.AuroraTightSmall
namespace Ternary.Active.Refine.Foot.Offset.AuroraT
open SurgeT
set_option maxHeartbeats 700000
private theorem roundTen {Z P n : Nat} (t : Z=10*n) :
    (6*P=5*Z+2 → Z≤259 → Z≤240) ∧
    (6*P=5*Z → Z≤258 → Z≤240) ∧
    (6*P=5*Z+2 → Z≤277 → Z≠260 → Z≤230) ∧
    (6*P=5*Z+8 → Z≤269 → Z≠260 → Z≠230 → Z≤200) ∧
    (6*P=5*Z+6 → Z≤269 → Z≤240) ∧
    (6*P=5*Z → Z<120 → Z≤90) := by
  subst Z
  repeat' constructor
  all_goals omega

private theorem roundSix {Z P : Nat} (e : 6*P=5*Z+4)
    (b : Z≤265) (x : Z≠262) : Z≤256 := by omega

private theorem parity {Z P r S n : Nat} (t : Z=10*n) (u : 6*P=5*Z+r+3*S) :
    (r+S)%2=0 := by omega

theorem rates {Z E P J S B G q U : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (t : 24*S + 12*J + E ≤ 10*q)
    (nosolo : J=1 → 10*Z+6*S+12 ≤ 12*P)
    (clean : 10*Z+8*J=12*P → J=0 → E≤29 → Z≤255)
    (rows : J=0 → 12*P≤10*Z+6*S+4 → 4*Z≤1080+E)
    (skip : J=0 → E<40 → 12*P≤10*Z+6*S+4 → Z≠260)
    (extra : J=0 → S=2 → 12*P≤10*Z+6*S+4 → Z≠230)
    (edge : J=0 → 12*P≤10*Z+8 → Z≠262)
    (odd : J=0 → 12*P≤10*Z+6*S+8 → Z≠256)
    (full : 10*Z+8*J=12*P → J=0 → E≤29 → Z≤240 → Z<120)
    (noSingle : J=0 → 3≤Z → 12*P≤10*Z+6*S+2 → S=0)
    (mix : 10*Z+8*J+6*S ≤ 12*P)
    (base : q + 5*Z=6*P+6*G+B)
    (tenth : J=0 → 4≤Z → 12*P≤10*Z+6*S+6 → ∃ n, Z=10*n)
    (small : J=0 → B=0 ∨ E≤11 ∧ S=0 → Z≤240 → 6*P≤5*Z+2 → Z<120)
    (tight : J=0 → B=0 → 10*P + 13*U ≤ 1620 + 15*Z + 5*S)
    (waste : 7*Z ≤ 7*U + E) :
    4*Z + 504*S + 123*G ≤ 250*q + 170*B := by
  let r := q - (3*S+B+6*G)
  have eq : q = r + 3*S + B + 6*G := by unfold r;omega
  have four : 4*J ≤ r := by unfold r;omega
  by_cases high : 5832 ≤ 1120*r + 1152*S + 1970*B + 6105*G + 36*J
  · omega
  have g : G=0 := by omega
  have ans : 4*Z ≤ 250*r + 246*S + 420*B → 4*Z + 504*S + 123*G ≤ 250*q + 170*B := by omega
  apply ans
  have res : 6*P=5*Z+r+3*S := by omega
  have cap : E+12*J≤10*r+6*S+10*B := by omega
  clear ans t mix base
  by_cases little : Z < 4
  · have : 0<r+S+B := by omega
    omega
  have j : J=0 := by
    by_cases p : J=1
    · have := nosolo p;omega
    omega
  by_cases large : 4 ≤ r
  · have b : B=0 := by omega
    have t0 := tight j b
    by_cases z : r=4 ∧ S=0
    · have : Z≤265 := by omega
      have := roundSix (P:=P) (by omega) this (edge j (by omega))
      have a := odd j (by omega)
      have y : ∀ x u : Nat, 6*u=5*x+4 → x≤256 → x≠256 → x≤250 := by omega
      have := y Z P (by omega) (by omega) a
      omega
    omega
  obtain ⟨n,ten⟩ := tenth j (by omega) (by omega)
  have par := parity ten res
  obtain ⟨d1,d2,d3,d4,d5,d6⟩ := roundTen (P:=P) ten
  clear ten tenth
  by_cases low : r≤1
  · have ss := noSingle j (by omega) (by omega)
    have z : r=0 := by omega
    have := clean (by omega) j (by omega)
    have v := d2 (by omega) (by omega)
    have := full (by omega) j (by omega) v
    have := d6 (by omega) (by omega)
    omega
  by_cases p : r=3
  · have b : B=0 := by omega
    have o : S=1 := by omega
    have := tight j b
    have := d5 (by omega) (by omega)
    omega
  have z : r=2 := by omega
  by_cases many : 4≤S
  · have y := tight j (by omega);omega
  have sk := skip j (by omega) (by omega)
  by_cases b : B=0
  · have := tight j b
    by_cases e : S=0
    · have v := d1 (by omega) (by omega)
      have := small j (Or.inl b) v (by omega)
      omega
    have o : S=2 := by omega
    have := d4 (by omega) (by omega) sk (extra j o (by omega))
    omega
  have : B=1 ∧ S=0 := by omega
  have := rows j (by omega)
  have := d3 (by omega) (by omega) sk
  omega

open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

open HubTight

private theorem arith {Z E P J S B V N U : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (res : 60*V + 24*S + 12*J + E ≤ 60*N + 10*Z + 10*B)
    (nosolo : J=1 → 10*Z+6*S+12 ≤ 12*P)
    (clean : 10*Z+8*J=12*P → J=0 → E≤29 → Z≤255)
    (rows : J=0 → 12*P≤10*Z+6*S+4 → 4*Z≤1080+E)
    (skip : J=0 → E<40 → 12*P≤10*Z+6*S+4 → Z≠260)
    (extra : J=0 → S=2 → 12*P≤10*Z+6*S+4 → Z≠230)
    (edge : J=0 → 12*P≤10*Z+8 → Z≠262)
    (odd : J=0 → 12*P≤10*Z+6*S+8 → Z≠256)
    (full : 10*Z+8*J=12*P → J=0 → E≤29 → Z≤240 → Z<120)
    (noSingle : J=0 → 3≤Z → 12*P≤10*Z+6*S+2 → S=0)
    (mix : 10*Z+8*J+6*S ≤ 12*P)
    (tenth : J=0 → 4≤Z → 12*P≤10*Z+6*S+6 → ∃ n, Z=10*n)
    (small : J=0 → B=0 ∨ E≤11 ∧ S=0 → Z≤240 → 6*P≤5*Z+2 → Z<120)
    (tight : J=0 → B=0 → 10*P + 13*U ≤ 1620 + 15*Z + 5*S)
    (waste : 7*Z ≤ 7*U + E)
    (part : Z+P=V) (wt : 2*P ≤ N) :
    1254*V + 504*S ≤ 1377*N + 420*B := by
  let q := 6*N + Z + B - 6*V
  let G := N-2*P
  have eq : q + 6*V = 6*N+Z+B := by unfold q;omega
  have t : 24*S + 12*J + E ≤ 10*q := by omega
  have base : q + 5*Z=6*P+6*G+B := by unfold G;omega
  have a := rates lo both t nosolo clean rows skip extra edge odd full noSingle mix base tenth small tight waste
  unfold G at a
  omega

theorem island (h : Double L) (w : Five L) (s : Island L K a i) :
    1254*census 1 1 K + 504*subtotal K (single L) ≤
      1377*subtotal K (count L) + 420*subtotal K (lateHole L) := by
  refine arith (local_min h w s) (global_cap h w s) (residual h w s) ?_ ?_ (PrismT.cap h w s)
    (skip h w s) (SurgeT.Pair.skip230 h w s) (SurgeT.edge h w s)
    (skip256 h w s) (full120 h w s) (noSingle h w s)
    (VaultT.mixed h w s) (VaultT.tenth6 h w s) (small120 h w s)
    (RingTight.area h w s) (RingTight.waste h s) ?_ ?_
  · exact six h w s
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


/-- Under the cap-five hypothesis, the factor 214/235 is replaced by
418/459. No independent-block assumption is made. -/
theorem ratio (h : Double L) (w : Five L) : 418*2^d < 459*L.length := by
  have p := sum_rate h w (A:=1254) (C:=1377) 504 420 (by decide) (by decide)
    (fun _ _ _ s => AuroraT.island h w s)
  have q : ∀ n, 418*2^d ≠ 459*n := by
    clear p
    suffices ∀ m k, 418*2^m ≠ 459*k from this d
    intro m;induction m with
    | zero => intro k;omega
    | succ m ih =>
      intro k;rw [Nat.pow_succ];intro e
      exact ih (k/2) (by omega)
  have := q L.length;omega

end Ternary.Active.Refine.Foot.Offset.AuroraT
