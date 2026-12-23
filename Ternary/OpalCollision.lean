import Ternary.OpalNine
import Ternary.KiteSevenAxis
import Ternary.RealMixed

/-! A saturated nine-occurrence restriction forces a repeated mark
in any participating omitted-letter class of size at least two. -/
namespace Ternary.OpalCollision
open Lower Chart DawnMix CometCore HaloAxis KiteCore
open Active.Refine.Foot.Mixed (pointWindow point_count)
set_option maxHeartbeats 1800000
variable {d : Nat}

private theorem lift (i : Fin (d+1)) (j : Fin d) :
    ∃ k : Fin (d+1), ∀ b : Box (d+1), axis (shrink b i) j = axis b k := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨j.succ,fun _ => rfl⟩
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ⟨0,fun _ => rfl⟩
      | succ j =>
        obtain ⟨k,t⟩ := ih i j
        exact ⟨k.succ,fun b => t b.2⟩

private theorem small {A : List (Box (d+2))} (f : ∀ j, total A (flag j) ≤ 3)
    (i : Fin (d+2)) (v : Fin 3) (j : Fin (d+1)) :
    total (restrictList A i v) (flag j) ≤ 3 := by
  obtain ⟨k,t⟩ := lift i j
  rw [restrict_total]
  refine Nat.le_trans (total_le _ _ _ ?_) (f k)
  intro b _
  unfold flag
  rw [t]
  have e : (axis b i).hit v ≤ 1 := by
    cases axis b i <;> simp only [Side.hit] <;> split <;> omega
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2-size (axis b k)) e

theorem collision {A : List (Box (d+1))} (i : Fin (d+1)) (v w : Fin 3) (ne : v≠w)
    (u : ∀ j, ∀ b ∈ restrictList A i v, ∃ k, axis b j=.omitOne k)
    (a : 2 ≤ (KiteFace.hue A i w).length) :
    ∃ x : Window d, 2 ≤ Active.count (bucket A i (.omitOne w)) x := by
  let B := bucket A i (.omitOne w)
  have n : 2 ≤ B.length := by
    have e (b : Box (d+1)) : (axis b i == Side.omitOne w) =
        decide (axis b i=Side.omitOne w) := by
      by_cases z : axis b i=Side.omitOne w <;> simp [z]
    simpa only [B,bucket,KiteFace.hue,e,List.length_map] using a
  have sub (b) (m : b ∈ B) : b ∈ restrictList A i v := by
    obtain ⟨c,l,rfl⟩ := List.mem_map.mp m
    obtain ⟨mc,k⟩ := List.mem_filter.mp l
    have e : axis c i=.omitOne w := of_decide_eq_true k
    exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨mc,by simp [e,Side.hit,ne]⟩,rfl⟩
  change ∃ x : Window d, 2 ≤ Active.count B x
  generalize B=C at sub n ⊢
  match C with
  | [] | [_] => simp at n
  | b::c::L =>
    have p (j) : ∃ r t, axis b j=.omitOne r ∧ axis c j=.omitOne t := by
      obtain ⟨r,x⟩ := u j b (sub _ (by simp))
      obtain ⟨t,y⟩ := u j c (sub _ (by simp))
      exact ⟨r,t,x,y⟩
    obtain ⟨z,k⟩ := Kite.commonPair p
    unfold CometInd.inter at k
    refine ⟨pointWindow z,?_⟩
    rw [point_count]
    change 2 ≤ hit b z + (hit c z + tally L z)
    rcases hitBit b z with r|r <;> rcases hitBit c z with t|t <;>
      simp [r,t] at k ⊢ <;> omega

theorem exists_mark {A M : List (Box (d+1))} (h : Mixed A M)
    (f : ∀ j, total A (flag j) ≤ 3) (i : Fin (d+1))
    (m : (restrictList A i 0).length=9) (l : 9*2^d ≤ CometCore.weight (restrictList A i 0))
    (a : (KiteFace.hue A i 1).length=4) :
    ∃ x : Window d, 2 ≤ Active.count (bucket A i (.omitOne 1)) x := by
  apply collision i 0 1 (by decide) _ (by omega)
  cases d with
  | zero => exact fun j => Fin.elim0 j
  | succ d =>
    exact fun j => OpalNine.pure (EmberLift.twice (sliceMixed h i 0)) m l j (small f i 0 j)

end Ternary.OpalCollision
