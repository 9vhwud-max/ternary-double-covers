import Ternary.FoldTightVac
namespace Ternary.Active.Refine.Foot.Offset.FoldT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

theorem few (h : Double L) (w : Five L) (s : Island L K a i)
    (sm : subtotal K (spare L) < 20) :
    38*subtotal K (emptyAt L) + 152*subtotal K (multiple L) ≤
      9720 + 55*subtotal K (spare L) := by
  have cap (x) : 2*(K x * emptyAt L x) + 8*(K x * multiple L x) ≤
      2*sumI (fun j => mark L K j x) + K x * spare L x := by
    by_cases n : K x = 0
    · simp [n]
    by_cases z : count L x=0
    · obtain ⟨j,g⟩ := live_at h z
      simp only [emptyAt,z,ite_true,show K x=1 by have := s.binary x;omega,Nat.one_mul]
      by_cases e : spare L x < 10
      · obtain ⟨p,b⟩ := pure_of_small z g e
        simp [multiple,p.1.2.2.1]
        by_cases q : spare L x < 2
        · have a : mark L K j x = 1 := ite_eq_left ⟨n,p,by omega⟩
          have m := sumI_ge (fun u => mark L K u x) j
          rw [a] at m;omega
        omega
      unfold multiple;split <;> omega
    simp [multiple,z,emptyAt]
  have t := census_mono 1 1 cap
  rw [census_add,census_mul,census_mul,census_add,census_mul,census_sumI 1 1 (mark L K)] at t
  have l := low w s sm
  have y := (defect h w s).1
  unfold T at l
  unfold subtotal at *
  omega

theorem small (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0)
    (star : subtotal K (lateHole L)=0 ∨
      subtotal K (spare L) ≤ 11 ∧ subtotal K (single L)=0)
    (u : subtotal K (emptyAt L) ≤ 240)
    (tight : 6*subtotal K (occupied L) ≤ 5*subtotal K (emptyAt L)+2) :
    subtotal K (emptyAt L) < 200 := by
  apply Nat.lt_of_not_ge;intro b
  obtain ⟨j,f,eq⟩ := saturate h w s m (by omega) (by omega)
  have t : Regular L K a i j := by
    refine ⟨f,?_⟩
    rcases star with a|⟨e,r⟩
    · exact fun n z p => High.star h s m a n z p
    exact fun n z p => early h w s m e r n z p
  exact t.limit (by omega) (by omega) (by omega)

end Ternary.Active.Refine.Foot.Offset.FoldT
