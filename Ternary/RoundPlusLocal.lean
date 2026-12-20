import Ternary.RoundPlus
/-! Combined use of the two single tariffs.  Excess mass
is charged before neighbouring islands are pooled. -/
namespace Ternary.Active.Refine.Foot.Offset.RP
open Chart Lower Corner Cascade Toll Toll.Contact RG SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}


private theorem calcRates {Z E J S B H G q : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (small : E < 20 → 38*Z ≤ 9720 + 55*E)
    (clean : S=0 → J=0 → B=0 → 12 ≤ E)
    (t : 24*S + 12*J + E ≤ 10*q)
    (y : 40*S + H + 2*E ≤ 20*q + 12*B)
    (u : 240*S + 300*G + 50*B ≤ 50*q + 7*E)
    (lat : ∀ n, B=0 → q=n → (Z%6) = n%6) :
    Z + 330*S + 75*G ≤ 151*q + 119*B ∧
    10*Z + 3317*S + H + 755*G ≤ 1520*q + 1193*B := by
  have a : 300*G+408*S+84*J+50*B ≤ 120*q := by omega
  by_cases g : 1 ≤ G
  · by_cases b : 4 ≤ q
    · omega
    have : S=0 := by omega
    omega
  have z : G=0 := by omega
  by_cases e : 20 ≤ E
  · by_cases bad : q=2
    · by_cases r : B=0
      · have c : E=20 ∧ S=0 ∧ J=0 ∧ H=0 := by omega
        have m : Z≤304 := by omega
        have k : Z%6=2 := lat 2 r bad
        have : Z≤302 := by omega
        omega
      omega
    omega
  have f := small (by omega)
  by_cases j : 1 ≤ J
  · omega
  by_cases b : 3 ≤ S
  · omega
  rcases (show S=0 ∨ S=1 ∨ S=2 by omega) with k|k|k
  · by_cases m : B=0
    · have := clean k (by omega) m; omega
    by_cases q1 : q=1
    · have : E=10 := by omega
      have : Z ≤ 270 := by omega
      omega
    omega
  · by_cases q4 : q=4
    · by_cases r : B=0
      · have := lat 4 r q4; omega
      omega
    omega
  omega

private theorem arith {Z E P J S B H V N : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (small : E < 20 → 38*Z ≤ 9720 + 55*E)
    (clean : S=0 → J=0 → B=0 → 12 ≤ E)
    (res : 60*V + 24*S + 12*J + E ≤ 60*N + 10*Z + 10*B)
    (marks : 120*V + 40*S + H + 2*E ≤ 120*N + 20*Z + 32*B)
    (sp : 250*Z + 240*S ≤ 300*P + 7*E)
    (part : Z+P=V) (wt : 2*P ≤ N) :
    (756*V + 330*S ≤ 831*N + 270*B) ∧
    (7610*V + 3317*S + H ≤ 8365*N + 2713*B) := by
  let q := 6*N + Z + B - 6*V
  let G := N-2*P
  have eq : q + 6*V = 6*N+Z+B := by unfold q; omega
  have t : 24*S + 12*J + E ≤ 10*q := by omega
  have y : 40*S + H + 2*E ≤ 20*q + 12*B := by omega
  have u : 240*S + 300*G + 50*B ≤ 50*q + 7*E := by unfold G; omega
  have l : ∀ n, B=0 → q=n → (Z%6) = n%6 := by
    intro n b e
    have : Z + 6*N = n + 6*V := by omega
    exact (show Z%6 = (Z+6*N)%6 by simp).trans (this ▸ by simp)
  have a := calcRates lo both small clean t y u l
  unfold G at a; omega

theorem island (h : Double L) (w : Five L) (s : Island L K a i) :
    (756*census 1 1 K + 330*subtotal K (single L) ≤
      831*subtotal K (count L) + 270*subtotal K (lateHole L)) ∧
    (7610*census 1 1 K + 3317*subtotal K (single L) + subtotal K (thinMass L) ≤
      8365*subtotal K (count L) + 2713*subtotal K (lateHole L)) := by
  refine arith (local_min h w s) (global_cap h w s) ?_ ?_ (residual h w s) (RG.marks h w s)
    (single_reserve h w s) ?_ ?_
  · intro l
    have := low w s l
    have := defect h w s; omega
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

end Ternary.Active.Refine.Foot.Offset.RP
