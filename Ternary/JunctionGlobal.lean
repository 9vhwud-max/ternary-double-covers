import Ternary.JunctionCycle
import Ternary.JunctionWitness

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

/-- Above the ordinary tariff a crossing forces a full component.
The additional conclusion needs only the stated two-step conditions. -/
def Exposed (L : List (Box d)) :=
  ∃ x b c, Centre L x b c ∧ 18 < Junction.bill L x ∧ rich L x = 5 ∧
    (Regular L x b → Regular L x c → Quiet L x b → Quiet L x c →
      Junction.bill L x = 24 ∧ cycles L x b = 15 ∧
      ∃ D : List (Box d), D.Nodup ∧ (∀ t ∈ D, Extra L x b c t) ∧ 5 ≤ D.length)

theorem exposed (cov : Double L) (w : Five L)
    (a : 0 < census 1 1 (Junction.large L)) : Exposed L := by
  obtain ⟨x,e⟩ : ∃ x, 18 < Junction.bill L x := by
    apply Classical.byContradiction; intro no
    have z (x : Window d) : Junction.large L x = 0 := by
      unfold Junction.large; exact ite_eq_right (fun u => no ⟨x,u⟩)
    rw [funext z,census_const,Nat.zero_mul] at a
    contradiction
  have n := (large_full e).1
  obtain ⟨b,c,p⟩ := centre cov (branches (by omega : Junction.bill L x ≠ 0)).1
  refine ⟨x,b,c,p,e,n,fun rb rc qb qc => ?_⟩
  have r := extreme cov w p e rb rc qb qc
  have t := cycle_score cov w p n rb rc qb qc
  obtain ⟨D,m,h,_,l⟩ := extra_list cov w p n rb rc qb qc
  exact ⟨r.2.1,by omega,D,m,h,l e⟩

theorem nine_cases {R : List (Box 9)} (cov : Double R) (w : Five R)
    (bad : R.length < 512) :
    3073 + 2*census 1 1 (Junction.high R) ≤ 3*census 1 1 (charged R) ∨ Exposed R := by
  have scalar {a b c : Nat} (v : 3073 + 2*a ≤ 3*b + c) :
      3073 + 2*a ≤ 3*b ∨ 0 < c := by omega
  exact (scalar (Junction.nine cov w bad).1).imp_right (exposed cov w)

end Ternary.Active.Refine.Foot.Offset.Front.HubBox

namespace Ternary.Active.Refine.Foot.Offset.Front.Junction
open Chart Lower Corner Cascade RG SupportCode OuterPay
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}

/-- Divide the islands arbitrarily between two tariffs.  Later-rank
payments need not stay in either part. -/
theorem joint (h : Double L) (w : Five L) (bin : ∀ x, K x ≤ 1) (cl : ClosedOn L K) :
    25740*4^d + 572*census 1 1 (single L) + 15048*census 1 1 (free L) +
      15015*highMass L + 1980*census 1 1 K +
      8580*subtotal (Cascade.outside K) (high L) + 715*subtotal (Cascade.outside K) (spare L) ≤
    25740*(2^d*L.length) + 715*subtotal (Cascade.outside K) (bill L) +
      72*subtotal K (load L) := by
  have oc : ClosedOn L (Cascade.outside K) := by
    intro x i s v;unfold Cascade.outside;rw [cl x i s]
  have a := localNet h w oc
  have b := local840 h w cl
  have c := second h w
  have n := partition bin (count L)
  rw [census_count] at n
  have u := partition bin (fun _ => 1)
  simp only [subtotal,Nat.mul_one,census_const,Nat.one_mul] at u
  change census 1 1 K + census 1 1 (Cascade.outside K) = 4^d at u
  have := partition bin (surplusMark L)
  have := partition bin (single L)
  have := partition bin (free L)
  have := partition bin (lateHole L)
  unfold highMass
  omega

theorem clears (h : Double L) (w : Five L) (bin : ∀ x, K x ≤ 1) (cl : ClosedOn L K)
    {C : List (Dual.Pair d)} (idx : Free.Index L C)
    (price : 715*subtotal (Cascade.outside K) (bill L) + 72*subtotal K (load L) ≤
      1980*census 1 1 K + 15015*highMass L + 15048*census 1 1 (free L) +
      8580*subtotal (Cascade.outside K) (high L) + 715*subtotal (Cascade.outside K) (spare L)) :
    2 * total C (Free.volume L) < Free.credit L C ∧ 2^d < L.length := by
  have := joint h w bin cl
  have := Free.conservation h idx
  have := compulsory h
  constructor
  · omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

end Ternary.Active.Refine.Foot.Offset.Front.Junction
