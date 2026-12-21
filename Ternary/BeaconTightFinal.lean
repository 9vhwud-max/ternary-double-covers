import Ternary.BeaconTightSkip
import Ternary.BeaconTightEarly
import Ternary.BeaconTightResidue
namespace Ternary.Active.Refine.Foot.Offset.BeaconT
open SurgeT AuroraT
set_option maxHeartbeats 190000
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

private theorem zeroCost : ∀ n P : Nat, 6*P=5*(10*n) → 10*n≤325 → 10*n≤300 := by omega
private theorem step0 : ∀ x u : Nat, 6*u=5*x+4 → x≤250 → x≠250 →
          ¬(x=244 ∨ x=238 ∨ x=232 ∨ x=226 ∨ x=322) → x≤220 := by omega
private theorem step136 : ∀ n P : Nat, 6*P=5*(10*n)+6 → 10*n≤325 → 10*n≤300 := by omega
private theorem step224 : ∀ n P : Nat, 6*P=5*(10*n)+6 → 10*n<240 → 10*n≤210 := by omega
private theorem step312 : ∀ n : Nat, 10*n<120 → 10*n≤110 := by omega
private theorem tailStep : ∀ n P : Nat, 6*P=5*(10*n)+2 → 10*n<230 → 10*n≤200 := by omega

private theorem last4 {x u : Nat} (e : 6*u=5*x+4) (b : x≤324) (c : x≠322) : x≤316 := by omega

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
    (corners : J=0 → B=0 → 12*P ≤ 10*Z+8 → Z≠250)
    (resid : J=0 → 12*P ≤ 10*Z+6*S+8 → ¬(Z=244 ∨ Z=238 ∨ Z=232 ∨ Z=226 ∨ Z=322))
    (short : J=0 → B=0 → 12*P ≤ 10*Z+6*S+8 → 12*P ≤ 10*Z+16 → Z≠240)
    (late : J=0 → E<40 → S=0 → 12*P ≤ 10*Z+4 → Z≠230)
    (full : 10*Z+8*J=12*P → J=0 → E≤29 → Z≤240 → Z<120)
    (noSingle : J=0 → 3≤Z → 12*P≤10*Z+6*S+2 → S=0)
    (mix : 10*Z+8*J+6*S ≤ 12*P)
    (base : q + 5*Z=6*P+6*G+B)
    (tenth : J=0 → 4≤Z → 12*P≤10*Z+6*S+6 → ∃ n, Z=10*n)
    (small : J=0 → B=0 ∨ E≤11 ∧ S=0 → Z≤240 → 6*P≤5*Z+2 → Z<120)
    (tight : J=0 → B=0 → 10*P + 13*U ≤ 1620 + 15*Z + 5*S)
    (waste : 7*Z ≤ 7*U + E) :
    4*Z + 480*S + 108*G ≤ 220*q + 180*B := by
  let r := q - (3*S+B+6*G)
  have eq : q = r + 3*S + B + 6*G := by unfold r;omega
  have four : 4*J ≤ r := by unfold r;omega
  by_cases high : 5832 ≤ 970*r + 822*S + 1870*B + 5280*G + 36*J
  · omega
  by_cases g : G=0
  case neg =>
    have := tight (by omega) (by omega);omega
  have ans : 4*Z ≤ 220*r + 180*S + 400*B → 4*Z + 480*S + 108*G ≤ 220*q + 180*B := by omega
  apply ans
  have res : 6*P=5*Z+r+3*S := by omega
  have cap : E+12*J≤10*r+6*S+10*B := by omega
  clear ans t mix base eq
  by_cases little : Z < 4
  · have : 0<r+S+B := by omega
    omega
  by_cases six : r≥6
  · omega
  have j : J=0 := by
    by_cases p : J=1
    · have := nosolo p;omega
    omega
  by_cases large : 4 ≤ r
  · by_cases b : B=0
    case neg =>
      have eq' : r=4 ∧ B=1 ∧ S=0 := by omega
      have u := resid j (by omega)
      have := last4 (u:=P) (x:=Z) (by omega) (by omega) (by omega)
      omega
    have t0 := tight j b
    by_cases z : r=4 ∧ S=0
    · have : Z≤265 := by omega
      have := roundSix (P:=P) (by omega) this (edge j (by omega))
      have a := odd j (by omega)
      have y : ∀ x u : Nat, 6*u=5*x+4 → x≤256 → x≠256 → x≤250 := by omega
      have := y Z P (by omega) (by omega) a
      have := corners j b (by omega)
      have := resid j (by omega)
      have := step0 Z P (by omega) (by omega) (by omega) (by omega)
      omega
    have : Z ≤ 274 := by omega
    by_cases e : r=4 ∧ S=1
    · have helper : Z≤267 := by omega
      omega
    omega
  obtain ⟨n,ten⟩ := tenth j (by omega) (by omega)
  have par := parity ten res
  obtain ⟨d1,d2,d3,d4,d5,d6⟩ := roundTen (P:=P) ten
  clear tenth
  by_cases low : r≤1
  · have ss := noSingle j (by omega) (by omega)
    have z : r=0 := by omega
    by_cases f : B≥3
    · have := zeroCost n P (by omega) (by omega)
      omega
    have := clean (by omega) j (by omega)
    have v := d2 (by omega) (by omega)
    have := full (by omega) j (by omega) v
    have := d6 (by omega) (by omega)
    omega
  by_cases p : r=3
  · by_cases b : B=0
    case neg =>
      have : S=1 := by omega
      have := step136 n P (by omega) (by omega)
      omega
    have := tight j b
    by_cases m : S=1
    · have := d5 (by omega) (by omega)
      have := short j b (by omega) (by omega)
      have := step224 n P (by omega) (by omega)
      omega
    omega
  have z : r=2 := by omega
  by_cases many : 4≤S
  · have y := tight j (by omega);omega
  have := rows j (by omega)
  by_cases wide : B≥2 ∨ (B≥1 ∧ S≥2)
  · omega
  have sk := skip j (by omega) (by omega)
  by_cases b : B=0
  · have := tight j b
    by_cases e : S=0
    · have v := d1 (by omega) (by omega)
      have := small j (Or.inl b) v (by omega)
      have := step312 n (by omega)
      omega
    have o : S=2 := by omega
    have := d4 (by omega) (by omega) sk (extra j o (by omega))
    omega
  have : B=1 ∧ S=0 := by omega
  have := late j (by omega) (by omega) (by omega)
  have := d3 (by omega) (by omega) sk
  have := tailStep n P (by omega) (by omega)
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
    (corners : J=0 → B=0 → 12*P ≤ 10*Z+8 → Z≠250)
    (resid : J=0 → 12*P ≤ 10*Z+6*S+8 → ¬(Z=244 ∨ Z=238 ∨ Z=232 ∨ Z=226 ∨ Z=322))
    (short : J=0 → B=0 → 12*P ≤ 10*Z+6*S+8 → 12*P ≤ 10*Z+16 → Z≠240)
    (late : J=0 → E<40 → S=0 → 12*P ≤ 10*Z+4 → Z≠230)
    (full : 10*Z+8*J=12*P → J=0 → E≤29 → Z≤240 → Z<120)
    (noSingle : J=0 → 3≤Z → 12*P≤10*Z+6*S+2 → S=0)
    (mix : 10*Z+8*J+6*S ≤ 12*P)
    (tenth : J=0 → 4≤Z → 12*P≤10*Z+6*S+6 → ∃ n, Z=10*n)
    (small : J=0 → B=0 ∨ E≤11 ∧ S=0 → Z≤240 → 6*P≤5*Z+2 → Z<120)
    (tight : J=0 → B=0 → 10*P + 13*U ≤ 1620 + 15*Z + 5*S)
    (waste : 7*Z ≤ 7*U + E)
    (part : Z+P=V) (wt : 2*P ≤ N) :
    1104*V + 480*S ≤ 1212*N + 400*B := by
  let q := 6*N + Z + B - 6*V
  let G := N-2*P
  have eq : q + 6*V = 6*N+Z+B := by unfold q;omega
  have t : 24*S + 12*J + E ≤ 10*q := by omega
  have base : q + 5*Z=6*P+6*G+B := by unfold G;omega
  have a := rates lo both t nosolo clean rows skip extra edge odd corners resid short late full noSingle mix base tenth small tight waste
  unfold G at a
  omega

theorem island (h : Double L) (w : Five L) (s : Island L K a i) :
    1104*census 1 1 K + 480*subtotal K (single L) ≤
      1212*subtotal K (count L) + 400*subtotal K (lateHole L) := by
  refine arith (local_min h w s) (global_cap h w s) (residual h w s) ?_ ?_ (PrismT.cap h w s)
    (skip h w s) (SurgeT.Pair.skip230 h w s) (SurgeT.edge h w s)
    (skip256 h w s) (skip250 h w s) (residues h w s) (skip240 h w s) (BeaconT.skip230 h w s)
    (full120 h w s) (noSingle h w s)
    (VaultT.mixed h w s) (VaultT.tenth6 h w s) (small120 h w s)
    (RingTight.area h w s) (RingTight.waste h s) ?_ ?_
  · exact AuroraT.six h w s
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


/-- Under the cap-five hypothesis, the factor 418/459 is replaced by
92/101. No independent-block assumption is made. -/
theorem ratio (h : Double L) (w : Five L) : 92*2^d < 101*L.length := by
  have p := sum_rate h w (A:=1104) (C:=1212) 480 400 (by decide) (by decide)
    (fun _ _ _ s => BeaconT.island h w s)
  have q : ∀ n, 92*2^d ≠ 101*n := by
    clear p
    suffices ∀ m k, 92*2^m ≠ 101*k from this d
    intro m;induction m with
    | zero => intro k;omega
    | succ m ih =>
      intro k;rw [Nat.pow_succ];intro e
      exact ih (k/2) (by omega)
  have := q L.length;omega

end Ternary.Active.Refine.Foot.Offset.BeaconT
