import Ternary.RedpollWidth

namespace Ternary.Redpoll
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover
variable {d : Nat} {L : List (Box d)} {v : Window d} {U Z : Weight d}
open Loon Parula Merganser
variable {p q h c : Nat}

/-! Deletion of all high counts at once. -/

section
open Nightingale
variable {T : Nat}

def peak (T : Nat) (L : List (Box d)) (v : Window d) :=
  if T<countAt L v then 1 else 0

theorem peak_sum (T : Nat) (L : List (Box d)) :
    T*census 1 1 (peak T L) ≤ 2^d*L.length := by
  rw [←Heron.pure_count,←census_mul]
  apply census_mono
  intro v; unfold peak
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

theorem unmarked (U : Weight d) (T : Nat) (L : List (Box d)) (v : Window d) :
    Loon.mass (book U T L) v = light U T L v := by
  by_cases hu : U v = 0
  · by_cases ht : T<countAt L v
    · simp [Loon.mass,book,missing,Nightingale.excess,light,hu,ht,Nat.not_le_of_gt ht]
    · simp [Loon.mass,book,missing,Nightingale.excess,light,hu,ht,Nat.le_of_not_lt ht] <;> rfl
  simp [Loon.mass,book,missing,Nightingale.excess,light,hu]

theorem cloak (ht : Shadow U Z) (T : Nat) (L : List (Box d)) :
    Shadow (missing U T L) (canopy Z (peak T L)) := by
  have le (v : Window d) : Nightingale.excess U T L v≤peak T L v := by
    unfold Nightingale.excess peak
    split <;> split <;> omega
  constructor
  · intro v
    have := ht.keep v
    have := le v
    unfold missing canopy
    omega
  · intro v hv i
    unfold canopy
    by_cases he : 0<U v
    · have := ht.up v he i
      omega
    · have := le v
      have := ahead v (peak T L) i
      unfold missing at hv
      omega

theorem peak_price {j : Nat} (hd : 0<d) (hm : d*L.length≤c*2^d)
    (ht : 6*j*c+1≤T) (Z : Weight d) :
    j*census 1 1 (canopy Z (peak T L)) ≤ j*census 1 1 Z+4^d := by
  have hh := canopy_bound Z (peak T L)
  have he : j*(1+5*d)*census 1 1 (peak T L) ≤ 4^d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<T by omega)
    have hp := Nat.mul_le_mul_right (j*T*census 1 1 (peak T L)) (show 1+5*d≤6*d by omega)
    have := Nat.mul_le_mul_left (6*j*d) (peak_sum T L)
    have := Nat.mul_le_mul_left (6*j*2^d) hm
    have := Nat.mul_le_mul_right (4^d) (show 6*j*c≤T by omega)
    rw [show 4^d = 2^d*2^d by rw [←Nat.mul_pow]] at *
    grind
  have := Nat.mul_le_mul_left j hh
  grind
end

/-! A fixed multiplicity cap and a square-root rank strip, simultaneously. -/

section
open Nightingale
open Zosterops (tune)
variable {A B F T : Nat}

theorem charge_light (cov : Double L) (pr : PanelRate L A B F)
    (hd : 0<d) (hf : 0<F) (h T : Nat) :
    12*A*4^d ≤ margin B (flat A (tune F)) d (3*h+4)*
        census 1 1 (light (blur (3*h+4) L) T L) +
      priceTag A (tune F)*census 1 1 (canopy (veil h L) (peak T L)) := by
  let U := blur (3*h+4) L
  have hb := flat_bill cov pr (full_price U T L) (cloak (guarded h L) T L) hf hd
  have hd' := Nat.mul_le_mul_left B (depth_sum (narrow (3*h+4) L) T)
  have he : Loon.mass (book U T L) = light U T L := funext (unmarked U T L)
  rw [he] at hb
  change 12*A*4^d ≤ margin B (flat A (tune F)) d (3*h+4)*census 1 1 (light U T L) + _
  change B*(2*census 1 1 (depth (book U T L))) ≤
    B*((d+(3*h+4))*census 1 1 (Loon.mass (book U T L))) at hd'
  rw [he] at hd'
  unfold margin
  grind

theorem price_light {a x y : Nat} (cov : Double L) (ha : 1≤a) (hd : 0<d)
    (hx : x*(beta a+1)<y*(12*alpha a)) (hc : 2*x*flat (alpha a) (tune (gamma a))≤d)
    (hw : 2*x*beta a*(3*h+4)≤d) (T : Nat) :
    x*4^d ≤ y*d*census 1 1 (light (blur (3*h+4) L) T L) +
      x*priceTag (alpha a) (tune (gamma a))*census 1 1 (canopy (veil h L) (peak T L)) := by
  have hs := charge_light cov (use_rate cov ha) hd (gamma_pos a) h T
  have ht := Nat.mul_le_mul_right d (show x*(beta a+1)+1≤y*(12*alpha a) from hx)
  have hm : x*margin (beta a) (flat (alpha a) (tune (gamma a))) d (3*h+4) ≤
      y*(12*alpha a)*d := by unfold margin; grind
  have := Nat.mul_le_mul_right (census 1 1 (light (blur (3*h+4) L) T L)) hm
  have := Nat.mul_le_mul_left x hs
  have he : 0<12*alpha a := Nat.mul_pos (by decide) (alpha_pos a)
  have := Nat.le_mul_of_pos_left (x*priceTag (alpha a) (tune (gamma a))*
    census 1 1 (canopy (veil h L) (peak T L))) he
  apply Nat.le_of_mul_le_mul_left _ he
  grind

/-- The width can be of order square root of n even when every
high-multiplicity window is simultaneously discarded. -/
theorem gaussian (hp : p*131<q*3186) (c : Nat) :
    ∃ D K R T : Nat, ∀ {n w : Nat} {X : List (Box n)},
      D≤n → K*n^2≤w^4 → R*(3*w+4)≤n → Double X → n*X.length ≤ c*2^n →
      p*4^n ≤ q*n*census 1 1 (light (blur (3*w+4) X) T X) := by
  let x := 263*p+2
  let a := 110*x+1
  let j := x*priceTag (alpha a) (tune (gamma a))
  let C := flat (alpha a) (tune (gamma a))
  let T := 6*j*c+1
  have hp' : x*131 < (263*q)*3186 := by unfold x; omega
  have ht : x*(beta a+1)<(263*q)*(12*alpha a) := Kiskadee.tune_for hp'
  refine ⟨2*x*C+1,(j+1)*(27+18*c),2*x*beta a,T,?_⟩
  intro n w X hd hw hr cov hm
  have hn : 0<n := by omega
  have hb := price_light cov (show 1≤a by unfold a; omega) hn ht
    (show 2*x*C≤n by omega) hr T
  have hv := afford hn hm hw
  have he := peak_price hn hm (show 6*j*c+1≤T from Nat.le_refl _) (veil w X)
  change x*4^n ≤ (263*q)*n*census 1 1 (light (blur (3*w+4) X) T X) +
    j*census 1 1 (canopy (veil w X) (peak T X)) at hb
  unfold x at hb
  grind
end

end Ternary.Redpoll
