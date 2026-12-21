import Ternary.CylinderCore

namespace Ternary.Active.Refine.Foot.Offset.Free.Cylinder
open Lower Chart SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}

def small (k : Nat) (b : Box d) := if pairs b ≤ k then 1 else 0
def pop (L : List (Box d)) (k : Nat) := total L (small k)

theorem low_mass (L : List (Box d)) :
    census 1 1 (Boost.light L) = 2^d * pop L 3 := by
  unfold Boost.light pop
  rw [census_total 1 1 L (fun x b => Boost.low x b),←total_scale]
  apply congrArg (total L)
  funext b
  by_cases p : pairs b ≤ 3 <;> simp [Boost.low,p,small,odd_count,census_const]

theorem gain_cap (L : List (Box d)) : Boost.gain L ≤ 6 * (2^d * pop L 3) := by
  have a := Boost.recv (Boost.hits L)
  have q := census_mono 1 1 (fun x => show sumI (fun i => Boost.hits L i x) ≤
      3 * Boost.light L x from by have := Boost.alloc L x; omega)
  have t := census_mono 1 1 (fun x => show Boost.bonus L x ≤
      3 * Boost.light L x + Boost.received (Boost.hits L) x from Nat.sub_le _ _)
  rw [census_mul,low_mass] at q
  rw [census_add,census_mul,low_mass] at t
  unfold Boost.gain; omega

theorem mid_cap (L : List (Box d)) : Cross.mids L ≤ 6 * (2^d * pop L 3) := by
  unfold Cross.mids
  rw [←low_mass,←census_mul]
  apply census_mono; intro x
  unfold Cross.extra; split
  · rename_i t
    obtain ⟨_,b,c,e,m⟩ := t
    have w (a) (q : a ∈ atPoint L x) (p : pairs a ≤ 3) : 1 ≤ Boost.light L x := by
      obtain ⟨h,g⟩ := Carrier.marked.mp q
      have s := Orbit.item (Boost.low x) h
      simpa [Boost.low,p,g,Boost.light] using s
    rcases (show pairs b ≤ 3 ∨ pairs c ≤ 3 by omega) with k|k
    · have := w b (by simp [e]) k; omega
    have := w c (by simp [e]) k; omega
  exact Nat.zero_le _

noncomputable def chest (L : List (Box d)) :=
  4 * (2^d * total L rate) + Cross.bonusAll L

theorem cap (L : List (Box d)) : chest L ≤ 36 * (2^d * pop L 3) := by
  have f : total L rate ≤ 3 * pop L 3 := by
    unfold pop; rw [←total_scale]
    apply total_le; intro b _
    unfold small rate; split <;> omega
  have q : Cross.doubles L ≤ pop L 3 := by
    apply total_le; intro b _
    unfold small; split <;> split <;> omega
  have a := Nat.mul_le_mul_left (2^d) f
  rw [Nat.mul_left_comm] at a
  have b := Nat.mul_le_mul_left (2^d) q
  have := gain_cap L; have := mid_cap L
  unfold chest Cross.bonusAll
  omega

end Ternary.Active.Refine.Foot.Offset.Free.Cylinder
