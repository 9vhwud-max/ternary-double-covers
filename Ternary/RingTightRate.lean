import Ternary.RingTightArea
/-! The improved local rate and its transfer through second-rank prices. -/
namespace Ternary.Active.Refine.Foot.Offset.RingTight
open Chart Lower Corner Cascade Toll Toll.Contact RG
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

open High HubTight

private theorem rates {Z E J S B G q U : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (small : E < 20 → J=0 → 38*Z + 440 ≤ 9720 + 55*E)
    (clean : S=0 → J=0 → B=0 → 12 ≤ E)
    (t : 24*S + 12*J + E ≤ 10*q)
    (u : 240*S + 300*G + 50*B ≤ 50*q + 7*E)
    (tight : J=0 → B=0 → 50*Z + 10*q + 78*U ≤ 9720 + 90*Z + 30*S + 60*G)
    (waste : 7*Z ≤ 7*U + E)
    (even : E=10 → J=0 → S=0 → ∃ u, Z=5*u)
    (nogap : S=1 → E<20 → J=0 → B=0 → q≠4)
    (lat0 : q=1 → B=1 → Z%6=0)
    (lat : ∀ n, B=0 → q=n → (Z%6) = n%6) :
    2*Z + 576*S + 126*G ≤ 254*q + 226*B := by
  have a : 300*G+408*S+84*J+50*B ≤ 120*q := by omega
  by_cases low : q=2
  · by_cases r : B=0
    · have := tight (by omega) r
      have := lat 2 r low
      clear small clean tight even nogap lat0 lat
      omega
    clear small clean tight waste even nogap lat0 lat
    omega
  by_cases large : 7 ≤ q
  · clear small clean tight waste even nogap lat0 lat
    omega
  by_cases g : 1 ≤ G
  · by_cases b : 4 ≤ q
    · omega
    have : S=0 := by omega
    omega
  have z : G=0 := by omega
  by_cases e : 20 ≤ E
  · clear small clean tight waste even nogap lat0 lat
    have : S ≤ 1 := by omega
    by_cases u : 1 ≤ S
    · have : 5 ≤ q := by omega
      omega
    omega
  clear tight waste lat
  by_cases j : 1 ≤ J
  · have : 3 ≤ q := by omega
    by_cases g : S=0
    · omega
    by_cases b : S=1 <;> omega
  have f := small (by omega) (by omega)
  by_cases b : 3 ≤ S
  · omega
  rcases (show S=0 ∨ S=1 ∨ S=2 by omega) with k|k|k
  · by_cases m : B=0
    · have := clean k (by omega) m; omega
    by_cases q1 : q=1
    · have et : E=10 := by omega
      obtain ⟨c,hc⟩ := even et (by omega) k
      by_cases b : B=1
      · have := lat0 q1 b; omega
      omega
    omega
  · by_cases q4 : q=4
    · by_cases r : B=0
      · exact False.elim (nogap k (by omega) (by omega) r q4)
      omega
    omega
  omega

private theorem arith {Z E P J S B V N U : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (small : E < 20 → J=0 → 38*Z + 440 ≤ 9720 + 55*E)
    (clean : S=0 → J=0 → B=0 → 12 ≤ E)
    (res : 60*V + 24*S + 12*J + E ≤ 60*N + 10*Z + 10*B)
    (sp : 250*Z + 240*S ≤ 300*P + 7*E)
    (tight : J=0 → B=0 → 10*P + 13*U ≤ 1620 + 15*Z + 5*S)
    (waste : 7*Z ≤ 7*U + E)
    (even : E=10 → J=0 → S=0 → ∃ u, Z=5*u)
    (nogap : J=0 → B=0 → E<20 → S=1 → 50*Z+40 < 60*P)
    (part : Z+P=V) (wt : 2*P ≤ N) :
    1272*V + 576*S ≤ 1398*N + 480*B := by
  let q := 6*N + Z + B - 6*V
  let G := N-2*P
  have eq : q + 6*V = 6*N+Z+B := by unfold q; omega
  have t : 24*S + 12*J + E ≤ 10*q := by omega
  have u : 240*S + 300*G + 50*B ≤ 50*q + 7*E := by unfold G; omega
  have l : ∀ n, B=0 → q=n → (Z%6) = n%6 := by
    intro n b e
    have : Z + 6*N = n + 6*V := by omega
    exact (show Z%6 = (Z+6*N)%6 by simp).trans (this ▸ by simp)
  have l0 : q=1 → B=1 → Z%6=0 := by
    intro g b
    have : Z + 6*N = 6*V := by omega
    exact (show Z%6 = (Z+6*N)%6 by simp).trans (this ▸ by simp)
  have p : J=0 → B=0 → 50*Z + 10*q + 78*U ≤ 9720 + 90*Z + 30*S + 60*G := by
    intro j b
    have := tight j b; unfold G; omega
  have f (s : S=1) (e : E<20) (j : J=0) (b : B=0) : q≠4 := by
    have := nogap j b e s; omega
  have a := rates lo both small clean t u p waste even f l0 l
  unfold G at a
  clear tight small nogap clean even
  omega

theorem island (h : Double L) (w : Five L) (s : Island L K a i) :
    1272*census 1 1 K + 576*subtotal K (single L) ≤
      1398*subtotal K (count L) + 480*subtotal K (lateHole L) := by
  refine arith (local_min h w s) (global_cap h w s) ?_ ?_ (residual h w s)
    (RP.single_reserve h w s) (RingTight.area h w s) (RingTight.waste h s) (exception_balance h w s) (gap h w s) ?_ ?_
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
  unfold subtotal
  rw [←census_mul]
  apply census_mono
  intro x
  have t : count L x % 4 + 2*carry L x = 2 := carry_formula h x
  rw [Nat.mul_left_comm 2]
  apply Nat.mul_le_mul_left
  unfold occupied; split <;> omega


/-- Under the cap-five hypothesis, the factor 434/477 is replaced by
212/233. No independent-block assumption is made. -/
theorem ratio (h : Double L) (w : Five L) : 212*2^d < 233*L.length := by
  have p := sum_rate h w (A:=1272) (C:=1398) 576 480 (by decide) (by decide)
    (fun _ _ _ s => RingTight.island h w s)
  have q : ∀ n, 212*2^d ≠ 233*n := by
    clear p
    suffices ∀ m k, 212*2^m ≠ 233*k from this d
    intro m;induction m with
    | zero => intro k;omega
    | succ m ih =>
      intro k;rw [Nat.pow_succ];intro e
      exact ih (k/2) (by omega)
  have := q L.length;omega

end Ternary.Active.Refine.Foot.Offset.RingTight
