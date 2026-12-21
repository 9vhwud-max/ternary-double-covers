import Ternary.BeaconTightSix
namespace Ternary.Active.Refine.Foot.Offset.BeaconT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k l : Fin d}
set_option maxHeartbeats 1000000


private theorem double (F : Window d → Nat) (bit : ∀ x, F x ≤ 1)
    (big : 2 ≤ census 1 1 F) : ∃ x y, x≠y ∧ F x=1 ∧ F y=1 := by
  obtain ⟨x,u⟩ : ∃ x, F x=1 := by
    apply Classical.byContradiction;intro no
    have z (x) : F x=0 := by have := bit x;have : F x ≠ 1 := fun h => no ⟨x,h⟩;omega
    rw [funext z,census_const,Nat.zero_mul] at big;omega
  apply Classical.byContradiction;intro no
  have y (t) : F t ≤ if t=x then 1 else 0 := by
    have := bit t
    by_cases e : t=x
    · rw [ite_eq_left e];omega
    have : F t ≠ 1 := fun v => no ⟨x,t,Ne.symm e,u,v⟩
    omega
  have c := census_mono 1 1 y
  rw [SurgeT.Pair.chart_point] at c;omega


theorem skip250 (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) (late : subtotal K (lateHole L)=0)
    (tight : 12*subtotal K (occupied L) ≤ 10*subtotal K (emptyAt L)+8) :
    subtotal K (emptyAt L) ≠ 250 := by
  intro big
  obtain ⟨j,u,_,q,A,cost,ok⟩ := budget h w s m (fun _ => 0)
    (by rw [sumI_zero];omega) 25 (by omega) (by decide)
  have f : Core L K a i j := ⟨⟨u,fun n z g => High.star h s m late n z g⟩,q⟩
  have p : 2 ≤ census 1 1 (vac L K a i j) := by
    have := f.many;have := f.fifty;omega
  have bare (x) (z : vac L K a i j x=1) : Bare L K a i j x := by
    unfold vac grid at z
    split at z
    · split at z
      · exact ⟨by assumption,by assumption⟩
      contradiction
    contradiction
  obtain ⟨x,y,ne,b,c⟩ := double (vac L K a i j)
    (by intro x;unfold vac grid;(repeat' split) <;>decide) p
  have := sixCorners f (bare x b) (bare y c) ne A ok
  omega

end Ternary.Active.Refine.Foot.Offset.BeaconT
