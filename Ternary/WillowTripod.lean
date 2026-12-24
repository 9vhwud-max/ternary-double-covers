import Ternary.WillowFive

/-! At most six minima; equality would force three two-section directions. -/
namespace Ternary.Willow
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t : I}

/-- A sharp counting reduction: six marks below size 81 can occur only
as two on each of exactly three axes. -/
theorem tripod (h : Double L) (m : L.length ≤ 80) :
    sumI (many L) ≤ 6 ∧
      (6 ≤ sumI (many L) →
        ∃ s a b, s≠a ∧ s≠b ∧ a≠b ∧ many L s=2 ∧ many L a=2 ∧ many L b=2 ∧
          ∀ r, Ready L r → r=s ∨ r=a ∨ r=b) := by
  by_cases u : ∃ s, Ready L s
  · obtain ⟨s,p⟩ := u
    obtain ⟨a,b,r,sa,sb,ab⟩ := contains_three h p
    have costs (k l : I) (d : k≠l) : many L k + many L l ≤ 4 := by
      by_cases z : 5 ≤ many L k + many L l
      · have := two_axes h d z; omega
      omega
    have e (i : I) : many L i ≤
        many L s*(if i=s then 1 else 0)+many L a*(if i=a then 1 else 0)+
          many L b*(if i=b then 1 else 0) := by
      by_cases z : many L i=0
      · omega
      rcases r i ((count_axis L i).2.2 (by omega)) with rfl|rfl|rfl <;>
        simp only [ite_true,Nat.mul_one] <;> omega
    have g := sumI_mono e
    rw [sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_mul,sumI_delta,sumI_delta,sumI_delta] at g
    have := costs s a sa; have := costs s b sb; have := costs a b ab
    exact ⟨by omega,fun k => ⟨s,a,b,sa,sb,ab,by omega,by omega,by omega,r⟩⟩
  have e (i : I) : many L i=0 := by
    by_cases a : 0 < many L i
    · exact False.elim (u ⟨i,(count_axis L i).2.2 a⟩)
    omega
  rw [funext e,sumI_zero]
  exact ⟨by decide,fun t => False.elim (by omega)⟩

theorem full_budget (h : Double L) (m : L.length ≤ 80) (x : Full L s) :
    sumI (many L) ≤ 5 := by
  obtain ⟨a,b,r,_,_,_⟩ := contains_three h (show Ready L s from ⟨0,x 0⟩)
  apply point_budget (m := 1) r
  intro t d
  by_cases p : 2 ≤ many L t
  · have := five_of_six h x (twice_iff.mpr p) d.symm; omega
  omega

theorem new_floor (h : Double L) (m : L.length ≤ 80) :
    750 ≤ total L (fun x => 6+pairs x) ∧
      (∀ s, Full L s → 751 ≤ total L (fun x => 6+pairs x)) ∧
      (L.length=78 → 282 ≤ total L pairs) := by
  have r := sumI_mono (count_cost h)
  have g : sumI (fun _ : I => 126) = 756 := by rfl
  rw [g,sumI_add,total_depth] at r
  have := (tripod h m).1
  refine ⟨by omega,fun s p => ?_,fun e => ?_⟩
  · have := full_budget h m p; omega
  · rw [total_plus,total_const] at r
    omega

end Ternary.Willow
