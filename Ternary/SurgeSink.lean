import Ternary.SurgeBlank
import Ternary.SurgeOpt
import Ternary.SurgePayGrid

namespace Ternary.Surge
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : Nat} {L : List (Box (n+1))}

theorem flatOdd (h : Double L) {y : Window n} (a : flat L y = 1) :
    count L (none,y) = 0 ∧ field L 0 (none,y) % 2 = 1 ∧
      ∀ j, (0:Fin (n+1)) ≠ j → field L j (none,y) % 2 = 0 := by
  unfold flat at a
  split at a
  case isFalse => contradiction
  rename_i b
  have z : count L (none,y) = 0 := b.1
  have f (j : Fin (n+1)) (e : (0:Fin (n+1)) ≠ j) : field L j (none,y) % 2 = 0 := by
    cases j using Fin.cases with
    | zero => exact False.elim (e rfl)
    | succ i => exact b.2 i
  have o : field L 0 (none,y) % 2 = 1 := by
    apply Classical.byContradiction;intro bad
    have ev (j) : term L (none,y) j % 2 = (0:Nat)%2 := by
      unfold term
      by_cases e : (0:Fin (n+1))=j
      · subst j;split <;> omega
      have := f j e;split <;> omega
    have p : carry L (none,y) = 0 := (mod_sum (g:=fun _ => 0) ev).trans (by rw [sumI_zero])
    have : count L (none,y) % 4 + 2*carry L (none,y) = 2 := carry_formula h _
    omega
  exact ⟨z,o,f⟩

private theorem alone (h : Double L) (s : Prism.Sink L) {y : Window n} (a : flat L y = 1)
    (u : Cut) : 36 ≤ extra L 0 (u,y) ∧ Junction.high L (none,y) = 1 := by
  obtain ⟨z,o,f⟩ := flatOdd h a
  apply solitary (d:=n+1) (x:=(u,y)) (i:=0) h z o f
  intro j e
  cases j using Fin.cases with
  | zero => exact False.elim (e rfl)
  | succ i => exact s i

theorem flatFund (h : Double L) (s : Prism.Sink L) :
    144*census 1 1 (flat L) ≤ profit L ∧
    census 1 1 (flat L) ≤ census 1 1 (Junction.high L) := by
  have one (y : Window n) :
      144*flat L y ≤ extra L 0 (none,y) +
        (extra L 0 (some 0,y) + extra L 0 (some 1,y) + extra L 0 (some 2,y)) := by
    by_cases a : flat L y = 1
    · have := (alone h s a none).1
      have := (alone h s a (some 0)).1
      have := (alone h s a (some 1)).1
      have := (alone h s a (some 2)).1
      omega
    have b : flat L y = 0 := ite_eq_right (fun t => a (ite_eq_left t))
    rw [b];exact Nat.zero_le _
  have two (y : Window n) :
      flat L y ≤ Junction.high L (none,y) +
        (Junction.high L (some 0,y) + Junction.high L (some 1,y) + Junction.high L (some 2,y)) := by
    by_cases a : flat L y = 1
    · have := (alone h s a none).2;omega
    have b : flat L y = 0 := ite_eq_right (fun t => a (ite_eq_left t))
    rw [b];exact Nat.zero_le _
  constructor
  · apply Nat.le_trans _ (sumI_ge (fun i => census 1 1 (extra L i)) 0)
    conv => rhs;rw [census]
    simp only [Nat.one_mul,←census_mul]
    exact census_mono 1 1 one
  conv => rhs;rw [census]
  simp only [Nat.one_mul]
  exact census_mono 1 1 two

theorem combined (h : Double L) (w : Five L) (s : Prism.Sink L)
    {g : Fin (n+1) → Window (n+1) → Nat} (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (budget : 24*4^n + 105*Prism.chosen g ≤
      105*census 1 1 (Prism.seen g) + 88*census 1 1 (flat L)) :
    2^(n+1) < L.length := by
  have := flatFund h s
  apply joint h w ok
  rw [Nat.pow_succ];omega

theorem sparsePay (h : Double L) (w : Five L) (s : Prism.Sink L)
    (u : 11*(n+3)*(oddSlice L 0 none).length ≤ 48*2^n) :
    4*census 1 1 (Junction.bill L) ≤ profit L + 48*census 1 1 (Junction.high L) ∧
    2^(n+1) < L.length := by
  have a := Nat.mul_le_mul_left (2^n) u
  rw [Nat.mul_left_comm _ 48,←Nat.mul_pow,show 2*2=4 by rfl,
    Nat.mul_left_comm (2^n) (11*(n+3)),Nat.mul_assoc 11] at a
  have b := Vault.prism h w
  rw [Nat.pow_succ] at b
  have := sparse h
  have := flatFund h s
  exact ⟨by omega,pay h w (by omega)⟩

theorem seventeen {A : List (Box 6)} (h : Double A) (w : Five A) (s : Prism.Sink A)
    (u : (oddSlice A 0 none).length ≤ 17) : 64 < A.length :=
  (sparsePay h w s (by omega)).2

/-- No trigger selection, no assumption on colour, no independent slices. -/
theorem rescued {A : List (Box 6)} (v : Visible A) (h : Double A) (w : Five A) :
    384 ≤ census 1 1 (flat A) ∧ 55296 ≤ profit A ∧
    4*census 1 1 (Junction.bill A) + 26112 ≤ profit A + 48*census 1 1 (Junction.high A) ∧
    64 < A.length := by
  have s : Prism.Sink A := terminal v h w
  have k : (oddSlice A 0 none).length = 15 := List.Perm.length_eq v
  have := flatFund h s
  have := sparse h
  have := Surge.six h w
  exact ⟨by omega,by omega,by omega,seventeen h w s (by omega)⟩

end Ternary.Surge
