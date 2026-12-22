import Ternary.EmberLiftSeven

/-! Fixed seeds for d=3 through 10, verified by integer powering.
The two-point clique test ensures at least seven ordinary occurrences. -/
namespace Ternary.EmberLift
open DawnMix CometBuild
set_option maxHeartbeats 2500000
variable {d r : Nat} {S M : List (Box d)}

def through (D : Nat) := ∀ j, j ≤ D → ∀ b, Realized j b → 2^j ≤ b

theorem downward {D : Nat} (h : Ordinary D) : through D := by
  intro j e y a
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le e
  obtain ⟨L,g,v⟩ := pad a t
  have := h L g
  rw [v,Nat.pow_add,Nat.mul_comm] at this
  exact Nat.le_of_mul_le_mul_left this (Nat.two_pow_pos t)

private theorem step {m s b T V : Nat} (u : s+m < T) (p : 7 ≤ s) (e : V ≤ b) :
    8*(s*V+m*b)+7*V*(T-8) ≤ 7*(V*T) + 8*b*(T-8) := by
  let w := T-8
  have a : s+m ≤ w+7 := by unfold w;omega
  have n := Nat.mul_le_mul (show m ≤ w by omega) e
  have y := Nat.mul_le_mul_left m e
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show m ≤ w by omega)
  have z := Nat.mul_le_mul_left q e
  have f := Nat.mul_le_mul_right V a
  have k : T = w+8 := by unfold w;omega
  change 8*(s*V+m*b)+7*V*w ≤ 7*(V*T) + 8*b*w
  rw [k,hq];rw [hq] at f
  grind

/-- Extremal comparison with the fictitious recurrence s=7 and m=2^d−8.
As long as the current normalized cost is at least 1, it dominates
the next step of *any* putative mixed violation. -/
theorem comparison {t b : Nat} (h : Mixed S M) (u : S.length + M.length < 2^d)
    (z : Realized r b) (lo : through (r+d*t)) :
    2^(r+d*t) + 7*2^r*(2^d-8)^t ≤ 8*b*(2^d-8)^t := by
  induction t generalizing r b with
  | zero =>
    have := lo r (by simp) b z
    simp;omega
  | succ t ih =>
    have v := lo r (by omega) b z
    obtain ⟨B,w,l⟩ := z
    obtain ⟨y,e⟩ := lifted h w
    rw [l] at e
    rw [Nat.mul_succ,show r+(d*t+d)=r+d+d*t by omega] at lo ⊢
    have a := ih (b:=(lift S M B).length) (r:=r+d) ⟨_,y,rfl⟩ lo
    rw [e,Nat.pow_add 2 r d] at a
    have c := Nat.mul_le_mul_right ((2^d-8)^t) (step u (sizeSeven h u) v)
    rw [Nat.pow_succ (2^d-8)]
    grind

def spec : Nat → List Nat × Nat
  | 3 => ([],2)
  | 4 => ([],4)
  | 5 => ([1],6)
  | 6 => ([2,1,1],9)
  | 7 => ([2,2,1],17)
  | 8 => ([3,2,2,1],30)
  | 9 => ([3,3,3,2,1,1],54)
  | _ => ([4,3,3,3,2,2,1],99)

theorem check : ∀ d : Fin 11, 3 ≤ d.val →
    let r := (seed (spec d.val).1).1
    let b := 2^r + (seed (spec d.val).1).2
    let t := (spec d.val).2
    r+d.val*t ≤ 2^d.val ∧
    8*b*(2^d.val-8)^t < 2^(r+d.val*t) + 7*2^r*(2^d.val-8)^t := by
  decide +kernel

theorem low (z : through (2^d)) (small : d ≤ 10) : Floor d := by
  intro S M h
  apply Classical.byContradiction
  intro u
  have f := Nat.lt_of_not_ge u
  have a : 3 ≤ d := by
    have := sizeSeven h f
    rcases (show 3 ≤ d ∨ d=0 ∨ d=1 ∨ d=2 by omega) with y|rfl|rfl|rfl
    · exact y
    all_goals simp at f;omega
  obtain ⟨g,w⟩ := check ⟨d,by omega⟩ a
  have b := (seeded (spec d).1).sound
  have e := comparison (t:=(spec d).2) h f b (fun j l => z j (Nat.le_trans l g))
  exact Nat.not_lt_of_ge e w

end Ternary.EmberLift
