import Ternary.HawfinchTraffic

/-! A rich source without two exits needs nine singleton occurrences. -/
namespace Ternary.Hawfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

theorem tally_tickets (A : List (Box d)) (i j : Fin d) :
    tickets A i j 0 + tickets A i j 1 + tickets A i j 2 ≤ singlesAt A i := by
  unfold tickets singlesAt
  induction A with
  | nil => exact Nat.le_refl _
  | cons b A ih =>
    have h (s : Side) (n : Nat) :
        n*(if s=.omitOne 0 then 1 else 0) +
        n*(if s=.omitOne 1 then 1 else 0) +
        n*(if s=.omitOne 2 then 1 else 0) ≤ n := by
      have ha : (if s=.omitOne 0 then 1 else 0) +
          (if s=.omitOne 1 then 1 else 0) +
          (if s=.omitOne 2 then 1 else 0) ≤ 1 := by cases s <;> rename_i t <;> revert t <;> decide
      rw [←Nat.mul_add,←Nat.mul_add]
      simpa using Nat.mul_le_mul_left n ha
    have := h (axis b j) (unit (axis b i))
    simp only [total_cons]
    omega

theorem nine {i j : Fin d} (p : ∀ v, 3 ≤ tickets A i j v) : 9≤singlesAt A i := by
  have := tally_tickets A i j
  have := p 0
  have := p 1
  have := p 2
  omega

theorem report {i j k : Fin d} (p : Together A i j k) : Joint A j i ∧ Joint A j k := by
  constructor
  · intro v
    obtain ⟨b,hb,he,hs,_⟩ := p v
    exact ⟨b,hb,he,hs⟩
  intro v
  obtain ⟨b,hb,he,_,ht⟩ := p v
  exact ⟨b,hb,he,ht⟩

theorem network (h : Mixed A M) (hp : A≠[]) (hn : A.length+M.length≤2^d) :
    ∃ R, Network A R := read_network (extract h hp hn)

theorem small_source {R : Fin d → Prop} (p : Network A R) (i : Fin d) (hi : R i)
    (q : singlesAt A i≤8) : ∃ j k, R j ∧ R k ∧ j≠k ∧ Joint A i j ∧ Joint A i k := by
  obtain ⟨j,k,hj,hk,ne,_,a,c⟩ := p.local_test i hi
  refine ⟨j,k,hj,hk,ne,a,?_⟩
  rcases c with t|⟨_,t⟩
  · exact t
  have := nine t
  omega

theorem rich_pair {R : Fin d → Prop} (p : Network A R) (i : Fin d)
    (hi : R i) (q : ¬∃ j k, R j ∧ R k ∧ j≠k ∧ Joint A i j ∧ Joint A i k) :
    9 ≤ singlesAt A i ∧ ∃ j k, R j ∧ R k ∧ i≠k ∧ Joint A i j ∧
      Together A i j k ∧ ∀ v, 3 ≤ tickets A i j v := by
  obtain ⟨j,k,hj,hk,ne,e,a,c⟩ := p.local_test i hi
  rcases c with t|⟨h,g⟩
  · exact False.elim (q ⟨j,k,hj,hk,ne,a,t⟩)
  exact ⟨nine g,j,k,hj,hk,e,a,h,g⟩

end Ternary.Hawfinch
