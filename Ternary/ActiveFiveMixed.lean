import Ternary.ActiveFive
import Ternary.ActiveFiveEight
import Ternary.StepNine

/-! Retain exactness in the three letter children, use the modular estimate
only for the star child, and round at each return from the recursion. -/

namespace Ternary.Active
open Lower Chart

variable {d : Nat} {L : List (Box d)}

def cascade (b a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => (3*cascade b a n + b*2^n + 1) / 2

theorem mixed_mask {r b a : Nat}
    (modular : ∀ l : List (Box r), Modular l → b ≤ l.length)
    (exactPrice : ∀ l : List (Box r), Double l → a ≤ l.length)
    (h : Double L) (mask : Word Bool d) (size : marked mask ≤ r) (hd : r ≤ d)
    (good : ∀ c, matchesMask mask c → count L c % 4 = 2) :
    cascade b a (d-r) ≤ L.length := by
  induction d with
  | zero =>
    have hr : r=0 := by omega
    subst r
    simpa [cascade] using exactPrice L h
  | succ n ih =>
    by_cases hr : r=n+1
    · subst r; simpa [cascade] using exactPrice L h
    obtain ⟨i,q,eq,hq⟩ := drop_mask mask (by omega)
    have childGood (u : Cut) (c : Window n) (hc : matchesMask q c) :
        count (oddSlice L i u) c % 4 = 2 := by
      rw [oddSlice_count]
      exact good _ (hq c u hc)
    have star := mask_lift modular q (by omega) (by omega) (childGood none)
    have child (v : Fin 3) :
        cascade b a (n-r) ≤ (oddSlice L i (some v)).length := by
      have he : oddSlice L i (some v) = restrictList L i v := by
        rfl
      exact ih (he.symm ▸ restrict_double h i v) q (by omega) (by omega) (childGood (some v))
    have hs := oddSlice_sizes L i
    have := child 0; have := child 1; have := child 2
    simp only [sum4,sum3] at hs
    rw [show n+1-r=n-r+1 by omega,cascade]
    omega

theorem eight_marked_integer (h : Double L) (mask : Word Bool d) (size : marked mask ≤ 8)
    (hd : 8 ≤ d) (off : ∀ i, axis mask i = false → inactive L i) :
    248 * 2^(d-8) ≤ L.length :=
  active_lift (fun _ => Modular.eight_integer) h mask size hd off

theorem eight_mixed (h : Double L) (mask : Word Bool d) (size : marked mask ≤ 8)
    (hd : 8 ≤ d) (off : ∀ i, axis mask i = false → inactive L i) :
    cascade 248 262 (d-8) ≤ L.length := by
  apply mixed_mask (fun _ => Modular.eight_integer) (fun _ => step_eight) h mask size hd
  intro c hc
  apply clean_count h
  intro i
  cases e : axis mask i with
  | false => exact .inl (off i e)
  | true => exact .inr (hc i e)

theorem nine_eight {L : List (Box 9)} (h : Double L) (mask : Word Bool 9)
    (size : marked mask ≤ 8) (off : ∀ i, axis mask i = false → inactive L i) :
    517 ≤ L.length :=
  eight_mixed h mask size (by decide) off

theorem ten_eight {L : List (Box 10)} (h : Double L) (mask : Word Bool 10)
    (size : marked mask ≤ 8) (off : ∀ i, axis mask i = false → inactive L i) :
    1024 ≤ L.length :=
  eight_mixed h mask size (by decide) off

end Ternary.Active
