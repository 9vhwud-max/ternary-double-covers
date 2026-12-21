import Ternary.WeakExGraph
import Ternary.Lift

namespace Ternary.Active.Refine.Foot.Offset.WeakEx
open Chart Lower Cascade SupportCode OuterPay Cycle
attribute [local instance] Mixed.eachCut
variable {d : Nat} {L : List (Box d)} {i j : Fin 4} {x : Window 4}

open Lift
variable {y : Window d}

theorem heads (cov : Double L) (a : Aligned L) (y : Window d) :
    Face (build 4 L) (fun x => pre x y) hd := by
  have f (i x) (p : flag i x = 1) : serves (build 4 L) (hd i) (pre x y) := by
    rw [serves_iff (aligned_step cov a),front_field cov]
    refine ⟨p,none,?_⟩
    rw [hd_put,mass,(rays _ _ p).2.2,(rays _ _ (fixed p none)).2.1]
    simp
  refine ⟨fun x i v => hd_put x y i v, fun i x p =>
    ⟨f i x p,by simp [mass,(rays _ _ p).2.1],?_⟩⟩
  have q (j) : vote (build 4 L) (pre x y) (tl j) = 0 := by
    apply ite_eq_right
    intro h; have t := h.1.1;rw [back_field,(rays _ _ p).2.1] at t;omega
  rw [crowd,split_sum,funext q,sumI_zero,Nat.add_zero]
  apply congrArg sumI;funext k
  by_cases z : flag k x = 1
  · rw [z];exact ite_eq_left (f k x z)
  have nz : ¬ serves (build 4 L) (hd k) (pre x y) :=
    fun h => z ((front_field cov x y k).symm.trans h.1.1)
  have t := flags k x
  exact (show vote (build 4 L) (pre x y) (hd k) = 0 from ite_eq_right nz).trans (by omega)

theorem light (m : thin x ≠ 0) (L : List (Box d)) (y : Window d) :
    count (build 4 L) (pre x y) = count L y := by
  obtain ⟨_,u,v⟩ := (profile x).1 m
  rw [mass,u,v,Nat.zero_add,Nat.one_mul]

theorem transported (cov : Double L) (a : Aligned L) (m : thin x ≠ 0) (y : Window d)
    (j : Fin d) : serves (build 4 L) (tl j) (pre x y) ↔ serves L j y := by
  rw [serves_iff (aligned_step cov a),serves_iff a,back_field,((profile x).1 m).2.2]
  simp only [show 1%2=1 by decide,Nat.one_mul,tl_put,light m]

theorem votes (cov : Double L) (a : Aligned L) (m : thin x ≠ 0) (y : Window d)
    (j : Fin d) : vote (build 4 L) (pre x y) (tl j) = vote L y j := by
  by_cases s : serves L j y
  · exact (show vote (build 4 L) (pre x y) (tl j) = 1 from
      ite_eq_left ((transported cov a m _ _).mpr s)).trans (ite_eq_left s).symm
  exact (show vote (build 4 L) (pre x y) (tl j) = 0 from
    ite_eq_right (mt (transported cov a m _ _).mp s)).trans (ite_eq_right s).symm

theorem weight (cov : Double L) (a : Aligned L) (m : thin x ≠ 0) (y : Window d) :
    crowd (build 4 L) (pre x y) = crowd L y := by
  have z (i) : vote (build 4 L) (pre x y) (hd i) = 0 := by
    apply ite_eq_right
    intro s;have t := s.1.1
    rw [front_field cov,cold (((profile x).1 m).1)] at t; contradiction
  rw [crowd,split_sum,funext z,sumI_zero,Nat.zero_add,funext (votes cov a m y)]
  rfl

theorem inherited (cov : Double L) (a : Aligned L) (m : thin x ≠ 0)
    {j : Fin d} (w : Weak L j y) : Weak (build 4 L) (tl j) (pre x y) := by
  refine ⟨(transported cov a m y j).mpr w.1,(light m L y).trans w.2.1,?_⟩
  have t := w.2.2
  simpa only [allAt,sum4,sum3,tl_put,send,ask,surplusMark,light m,weight cov a m,votes cov a m]
    using t

theorem copied (cov : Double L) (a : Aligned L) (m : thin x ≠ 0)
    (h : weakSet L y ≠ 0) : weakSet (build 4 L) (pre x y) ≠ 0 := by
  obtain ⟨j,b,w,u⟩ := OuterPay.witness.mp h
  refine OuterPay.witness.mpr ⟨_,_,inherited cov a m w,?_⟩
  clear h
  induction u with
  | here => exact Walk.here
  | @step c k _ s v ih =>
    rw [←tl_put];exact Walk.step ih ((transported cov a m _ _).mpr s) v

theorem row (cov : Double L) (a : Aligned L) (y : Window d) :
    120 + 132 * weakSet L y ≤ census 1 1 (fun x => weakSet (build 4 L) (pre x y)) := by
  have t : ∀ x, hot x + weakSet L y * thin x ≤ weakSet (build 4 L) (pre x y) := by
    intro x
    by_cases m : thin x = 0
    · rw [m,Nat.mul_zero,Nat.add_zero];exact weak_bound (heads cov a y) x
    have one : thin x = 1 := by rw [thin,ite_eq_left ((profile x).1 m).2.2]
    rw [((profile x).1 m).1,one,Nat.mul_one,Nat.zero_add]
    by_cases z : weakSet L y = 0
    · omega
    have := copied cov a m z
    have q : weakSet L y ≤ 1 := Nat.sub_le _ _
    omega
  have k := census_mono 1 1 t
  rw [census_add,census_mul,totals.1,totals.2,Nat.mul_comm] at k
  exact k

theorem growth (cov : Double L) (a : Aligned L) :
    120*4^d + 132*census 1 1 (weakSet L) ≤ census 1 1 (weakSet (build 4 L)) := by
  have h := census_mono 1 1 (row cov a)
  rw [census_add,census_const,census_mul] at h
  exact h

end Ternary.Active.Refine.Foot.Offset.WeakEx
