import Ternary.ParulaDeletion

namespace Ternary.Redpoll
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover
variable {d : Nat} {L : List (Box d)} {v : Window d} {U Z : Weight d}
open Loon Parula Merganser
variable {p q h c : Nat}

/-! Expand only the incidence term in the shadow. -/

section
/-- The cost of one unrestricted change, used only for exceptional
incidences, not for the exceptional star layers. -/
def fan (f : Weight d) (v : Window d) :=
  total (axes d) (fun i => inflate i f v)

theorem ahead (v : Window d) (f : Weight d) (i : Fin d) :
    f v ≤ fan f (put v i none) := by
  have hs : f v ≤ inflate i f (put v i none) := by
    have ht : f (put v i (axis v i)) = f v := congrArg f (put_back _ _)
    simp only [inflate,sum3,child,put_twice]
    have hc (z : Cut) : z=none ∨ z=some 0 ∨ z=some 1 ∨ z=some 2 := by
      cases z with
      | none => simp
      | some k => have : k=0 ∨ k=1 ∨ k=2 := by omega
                  simpa using this
    rcases hc (axis v i) with e|e|e|e <;> rw [e] at ht <;> omega
  unfold fan
  rw [sums]
  exact Nat.le_trans hs (sumI_ge (fun j => inflate j f (put v i none)) i)

theorem fan_bound (f : Weight d) : census 1 1 (fan f) ≤ 5*d*census 1 1 f := by
  unfold fan
  rw [census_list 1 1 (axes d) (fun v i => inflate i f v)]
  have ht := total_le (axes d) (fun i => census 1 1 (inflate i f))
    (fun _ => 5*census 1 1 f) (fun i _ => inflate_bill (by decide) (by decide) (by decide) i f)
  rw [total_const,axes_size] at ht
  grind

/-- If a window is erased due to an ambient tail or an individual
mark, charge the tail's shadow once and expand just the latter term. -/
def canopy (Z f : Weight d) (v : Window d) := Z v+f v+fan f v

theorem shadow_union {f : Weight d}
    (hn : ∀ v, U v≤1)
    (hh : ∀ v, 0<U v → (0<Z v ∧ ∀ i, 0<Z (put v i none)) ∨ 0<f v) :
    Shadow U (canopy Z f) := by
  constructor
  · intro v
    unfold canopy
    by_cases hv : 0<U v
    · have := hn v
      rcases hh v hv with ⟨he,_⟩|he <;> omega
    · omega
  · intro v hv i
    unfold canopy
    rcases hh v hv with ⟨_,he⟩|he
    · have := he i
      omega
    · have := ahead v f i
      omega

theorem canopy_bound (Z f : Weight d) :
    census 1 1 (canopy Z f) ≤ census 1 1 Z+(1+5*d)*census 1 1 f := by
  unfold canopy
  rw [census_add,census_add]
  have := fan_bound f
  grind
end

/-! One more star moves a window by at most one layer. -/

section
theorem step (v : Window d) (i : Fin d) :
    stars v ≤ stars (put v i none) ∧ stars (put v i none) ≤ stars v+1 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change stars v ≤ stars (d:=n+1) (none,v.2) ∧ stars (d:=n+1) (none,v.2) ≤ stars v+1
      simp only [stars,ite_true]
      split <;> omega
    | succ j =>
      have := ih v.2 j
      change stars v ≤ stars (d:=n+1) (v.1,put v.2 j none) ∧
        stars (d:=n+1) (v.1,put v.2 j none) ≤ stars v+1
      simp only [stars]
      split <;> omega

def ambient (h : Nat) (v : Window d) := if h<gap d (4*stars v) then 1 else 0
def mismatch (h : Nat) (L : List (Box d)) (v : Window d) :=
  if h^4<variation L v then 1 else 0
def veil (h : Nat) (L : List (Box d)) := canopy (ambient h) (mismatch h L)

theorem classify (h : Nat) (v : Window d) (he : 0<blur (3*h+4) L v) :
    (0<ambient h v ∧ ∀ i, 0<ambient h (put v i none)) ∨ 0<mismatch h L v := by
  by_cases hv : h+4<gap d (4*stars v)
  · left
    constructor
    · unfold ambient; split <;> omega
    · intro i
      have := step v i
      unfold ambient gap
      unfold gap at hv
      split <;> omega
  right
  unfold blur at he
  split at he
  · next hu =>
    rcases hu with hh|⟨b,hb,hh⟩
    · omega
    have hs := split_rank (pairs_le b) (stars v)
    have hw : h<gap (d-pairs b) (2*stars v) := by omega
    have ht := Nat.pow_lt_pow_left hw (show 4≠0 by decide)
    rw [gap_power] at ht
    have hp := total_at (fun a => boxLoss d (pairs a) (stars v)) hb
    change fourth (d-pairs b) (2*stars v) ≤ variation L v at hp
    unfold mismatch
    split <;> omega
  · omega

theorem guarded (h : Nat) (L : List (Box d)) :
    Shadow (blur (3*h+4) L) (veil h L) := by
  exact shadow_union (fun v => by unfold blur; split <;> omega) (classify h)

theorem ambient_mass (h d : Nat) :
    h^4*census 1 1 (d:=d) (ambient h) ≤ 27*d^2*4^d := by
  have he (v : Window d) : h^4*ambient h v ≤ fourth d (4*stars v) := by
    unfold ambient
    split
    · next ht =>
      rw [Nat.mul_one,←gap_power]
      exact Nat.pow_le_pow_left (by omega) _
    · simp
  have ht := census_mono 1 1 he
  rw [census_mul] at ht
  have := all_fourth d
  grind

theorem mismatch_mass (h : Nat) (L : List (Box d)) :
    h^4*census 1 1 (mismatch h L) ≤ 3*d^2*2^d*L.length := by
  rw [←census_mul]
  apply Nat.le_trans _ (variation_bound L)
  apply census_mono
  intro v
  unfold mismatch
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

theorem both_moments (h : Nat) (L : List (Box d)) :
    h^4*census 1 1 (veil h L) ≤ 27*d^2*4^d+(1+5*d)*3*d^2*2^d*L.length := by
  have := Nat.mul_le_mul_left (h^4) (canopy_bound (ambient h) (mismatch h L))
  have := ambient_mass h d
  have := Nat.mul_le_mul_left (1+5*d) (mismatch_mass h L)
  unfold veil
  grind
end

end Ternary.Redpoll
