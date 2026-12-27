import Ternary.HoatzinOver

namespace Ternary.Hoatzin
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo
open Gallinule Skua

/-! The panel estimate is a uniform price certificate. -/

section
variable {I : List (Fin d)}

theorem point_panel (P : Nat) {Q : Nat} (hq : 0<Q) (h : Double L) {a : Nat} (ha : 1≤a)
    (hi : I.Nodup) (c : Window d) :
    alpha a * panel P Q I c (meter L I) ≤
      beta a * panel P Q I c (priceAt L I) + gamma a * panel P Q I c (countAt L) := by
  have he := panel_price P hq h ha hi c
  have hr : (core L I c).length*panel P Q I c (countAt L) ≤
      panel P Q I c (priceAt L I) := by
    rw [←panel_mul]
    apply panel_le
    intro v hv
    rw [←core_eq L hv]
    exact rank_bill L I v
  have hm : panel P Q I c (meter L I) = panel P Q I c (useAt L (core L I c)) := by
    unfold panel
    apply congrArg
    funext v
    by_cases hv : shares I c v
    · rw [meter,core_eq L hv,useAt]
    · simp [gate,hv]
  rw [hm]
  exact Nat.le_trans he (Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _)

theorem aggregate (P : Nat) {Q : Nat} (hq : 0<Q) (h : Double L) {a : Nat} (ha : 1≤a)
    (hi : I.Nodup) :
    alpha a*census P Q (meter L I) ≤
      beta a*census P Q (priceAt L I) + gamma a*census P Q (countAt L) := by
  have ht := census_mono 1 1 (point_panel P hq h ha hi)
  simp only [census_mul,census_add,panels P Q hi] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^I.length from Nat.pow_pos (by decide))
  grind

theorem certified (h : Double L) {a : Nat} (ha : 1≤a) :
    Zosterops.Rate L (alpha a) (beta a) (gamma a) := by
  intro P Q hq I hi
  exact aggregate P hq h ha hi
end

/-! Improved unconditional bounds with rational quantifiers. -/

section
def constant (a : Nat) := Zosterops.correction (alpha a) (beta a) (gamma a)

theorem positive (a : Nat) : 0<gamma a := by unfold gamma; omega

/-- A family of unrestricted finite inequalities for the size of the
actual list, including repetitions. -/
theorem finite_bound (h : Double L) {a : Nat} (ha : 1≤a) :
    12*alpha a*2^d ≤ ((beta a+1)*d+constant a)*L.length :=
  Zosterops.uniform_bound h (certified h ha) (positive a)

theorem rational (h : Double L) {a p q : Nat} (ha : 1≤a)
    (hr : p*(beta a+1)<q*(12*alpha a)) (hd : p*constant a≤d) :
    p*2^d≤q*d*L.length :=
  Zosterops.stretch h (certified h ha) (positive a) (by unfold alpha; omega) hr hd

theorem advance (h : Double L) (hd : 2411*constant 4096≤d) :
    2411*2^d≤100*d*L.length :=
  rational h (a:=4096) (by decide) (by decide) hd

theorem tune_for {p q : Nat} (hp : p*1037 < q*25008) :
    p*(beta (607*p+1)+1)<q*(12*alpha (607*p+1)) := by
  have hn := Nat.mul_le_mul_left (2*(607*p+1)+1)
    (show p*1037+1≤q*25008 from hp)
  unfold alpha beta
  grind

/-- Every rational strictly below 25008/1037 works beyond an explicit
dimension, uniformly over all exact double covers of ternary cubes. -/
theorem eventual {p q : Nat} (hp : p*1037<q*25008) :
    ∃ D : Nat, ∀ {n : Nat} {W : List (Box n)}, D≤n → Double W →
      p*2^n ≤ q*n*W.length := by
  refine ⟨p*constant (607*p+1),?_⟩
  intro n W hd hw
  exact rational hw (a:=607*p+1) (by omega) (tune_for hp) hd
end

end Ternary.Hoatzin
