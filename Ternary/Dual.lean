import Ternary.Charging
import Ternary.Certificate

/-! Compatibility survives independent weights on every layer: the three
children of a given parent have the same number of stars. -/
namespace Ternary.Chart
open Lower
variable {d : Nat} {L : List (Box d)}

theorem layer_compare (h : Double L) (M : Nat → Nat) :
    census 1 1 (fun c => M (stars c) * (goodN L c *
      (3*(units L c).length * prodN (units L c)))) ≤
    census 1 1 (fun c => M (stars c) * (goodN L c * incident (units L c))) := by
  have hh (i : Fin d) :
      census 1 1 (fun c => M (stars c) * (good L c i *
        (3*(units L c).length * prodN (units L c)))) ≤
      census 1 1 (fun c => M (stars c) * (good L c i * incident (units L c))) := by
    apply grouped 1 1 i
    · intro c hc
      simp [good,hc]
    · intro c hc
      have hs (v : Fin 3) : stars (child c i v) = stars c - 1 := by
        have := stars_child c i hc v
        omega
      simpa only [sum3, hs, Nat.mul_add] using
        Nat.mul_le_mul_left (M (stars c - 1)) (compare_line h i c hc)
  have mulR (f : Fin d → Nat) (r : Nat) : sumI (fun i => f i * r) = sumI f * r := by
    simpa only [Nat.mul_comm r] using sumI_mul r f
  have hk := sumI_mono hh
  rw [← census_sumI, ← census_sumI] at hk
  simp only [sumI_mul, mulR] at hk
  exact hk

def receipt (L : List (Box d)) (F : Nat → Nat) (c : Window d) (b : Box d) :=
  30*F (stars c) + F (stars c+1)*(if (units L c).length = 2
    then 4*goodN L c+6*prodN (units L c) else 6*pairs b)

theorem Majorant.bound_one (s : Majorant d) (h : Double L)
    (c : Window d) (b : Box d) (hb : b ∈ units L c) :
    receipt L s.F c b + s.M (stars c) * (goodN L c * (2*pairs b+1)) ≤
      s.K (pairs b) (stars c) + s.M (stars c) * (goodN L c * (3*prodN (units L c))) := by
  have hg := good_le h c
  unfold receipt
  split
  · exact s.localCap _ _ _ _ (stars_le c) (pairs_le b) hg (prod_le _ hb)
  · next hn =>
    have z (i : Fin d) : prodAt (units L c) i = 0 := by
      unfold prodAt
      split
      · next he => simp [he] at hn
      · rfl
    have he : prodN (units L c) = 0 := by
      unfold prodN
      rw [show prodAt (units L c) = (fun _ => 0) from funext z, sumI_zero]
    rw [show goodN L c = 0 by omega]
    simpa using s.localCap _ _ (pairs b) 0 (stars_le c) (pairs_le b)
      (Nat.zero_le _) (Nat.le_refl _)

theorem Majorant.bound_all (s : Majorant d) (h : Double L) :
    census 1 1 (fun c => total (units L c) (receipt L s.F c)) ≤
    census 1 1 (fun c => total (units L c) (fun b => s.K (pairs b) (stars c))) := by
  have aux (c : Window d) :
      total (units L c) (receipt L s.F c) +
        s.M (stars c) * (goodN L c * incident (units L c)) ≤
      total (units L c) (fun b => s.K (pairs b) (stars c)) +
        s.M (stars c) * (goodN L c * (3*(units L c).length * prodN (units L c))) := by
    have he := total_le _ _ _ (s.bound_one h c)
    rw [total_plus, total_scale, total_scale] at he
    conv at he => rhs; rw [total_plus, total_const]
    rw [incident, show s.M (stars c) * (goodN L c * (3*(units L c).length * prodN (units L c))) =
      s.M (stars c) * (goodN L c * (3*prodN (units L c))) * (units L c).length by ac_rfl]
    exact he
  have he := census_mono 1 1 aux
  rw [census_add, census_add] at he
  have := layer_compare h s.M
  omega

end Ternary.Chart
