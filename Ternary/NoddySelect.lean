import Ternary.NoddyIncoming

/-! One mixed row meets the coupled budget. -/
namespace Ternary.Noddy
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot Mynah
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem average {α : Type} (T : List α) (f : α → α → Nat) (w : α → Nat)
    (m : T≠[]) (p : ∀ j∈T, total T (fun i => f i j) ≤ w j) :
    ∃ i∈T, total T (f i)≤w i := by
  apply Classical.byContradiction
  intro no
  have u : total T (fun i => w i+1) ≤ total T (fun i => total T (f i)) :=
    total_le _ _ _ (fun i h => Nat.lt_of_not_ge fun a => no ⟨i,h,a⟩)
  rw [total_plus,total_const,transpose] at u
  have h := total_le _ _ _ p
  have := List.length_pos_iff.mpr m
  omega

theorem choose (p : FlareCut.Balanced A) (s : Safe A) (t : ¬Pairs A) :
    ∃ i, Solo A i ∧ sumI (rateNet A i) ≤ 10+2*stake (singlesAt A i) := by
  let T := (List.finRange d).filter (fun j => decide (Solo A j))
  have z (j) : j∈T ↔ Solo A j := by simp [T]
  have m : T≠[] := by
    intro g
    exact t (fun j r => by have := (z j).mpr r;rw [g] at this;contradiction)
  have n : T.Nodup := List.Pairwise.filter _ (List.nodup_finRange d)
  obtain ⟨i,hi,u⟩ := average T (rateNet A) (fun j => 10+2*stake (singlesAt A j)) m
    (fun j hj => column_price p s ((z j).mp hj) n)
  refine ⟨i,(z _).mp hi,?_⟩
  unfold T at u
  rw [←Motmot.weighted] at u
  rw [as_list]
  apply Nat.le_trans _ u
  apply total_le
  intro k _
  by_cases y : Solo A k
  · rw [ite_eq_left y];exact Nat.le_refl _
  have r : ¬Sends A i k := fun q => y (joint_solo (Lyrebird.arrow p q))
  rw [(no_edge r).2]
  exact Nat.zero_le _

theorem lone (i : Fin d)
    (q : ∀ j k, Sends A i j → Sends A i k → j=k) :
    sumI (rateNet A i)≤8 := by
  by_cases a : ∃ j, Sends A i j
  · obtain ⟨j,h⟩ := a
    have g : sumI (rateNet A i) ≤
        sumI (fun t => 8*(if t=j then 1 else 0)) := by
      apply sumI_mono;intro t
      by_cases e : Sends A i t
      · rw [ite_eq_left (q t j e h),Nat.mul_one];exact price_unit _ _ _
      rw [(no_edge e).2];exact Nat.zero_le _
    rw [sumI_mul,sumI_delta,Nat.mul_one] at g
    exact g
  have e : rateNet A i = (fun _ => 0) := funext
    (fun j => (no_edge (fun z => a ⟨j,z⟩ : ¬Sends A i j)).2)
  rw [e,sumI_zero];decide

end Ternary.Noddy
