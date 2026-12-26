import Ternary.HoopoeLight

/-! All axes with singleton sides may be crowded. Cycles are allowed. -/
namespace Ternary.Hoopoe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

theorem holds (d : Nat) : Holds d := by
  induction d with
  | zero =>
    intro A M p _ h
    exact at_zero.basic _ _ p (fun i => Fin.elim0 i) 0 (by decide) (fills_zero h)
  | succ d ih => exact raise ih

/-- A strict bound in positive ordinary size. Neither disjointness of the
masks nor a cap on point multiplicities is required. -/
theorem filled (p : FlareCut.Balanced A) (q : Fine A) (h : Fills A M) :
    2^d+live A ≤ A.length+M.length := by
  exact holds d A M p q h

theorem fine_mixed (h : Mixed A M) (q : Fine A) :
    2^d+live A ≤ A.length+M.length :=
  filled (fun x => by have := h x;omega) q (Quartz.fills h)

theorem fine_double (h : Double A) (q : Fine A) : 2^d < A.length := by
  have y : Mixed A [] := by intro x;rw [h x];rfl
  have t := fine_mixed y q
  unfold live at t
  simp only [List.length_nil] at t
  have := Nat.two_pow_pos d
  split at t <;> omega

theorem three (p : FlareCut.Balanced A) (h : Fills A M)
    (k : ∀ i, Solo A i → ∃ v, pop A i v ≤ 3) :
    2^d+live A ≤ A.length+M.length := by
  apply filled p _ h
  intro i _ _ r
  obtain ⟨v,b⟩ := k i r.1
  have := r.2 v
  omega

theorem sparse (p : FlareCut.Balanced A) (h : Fills A M) (q : Sparse A) :
    2^d+live A ≤ A.length+M.length := by
  apply three p h
  rintro i ⟨b,hb,t,e⟩
  rcases q i with g|⟨v,g⟩
  · obtain ⟨u,c⟩ := g b hb;rw [e] at c;contradiction
  refine ⟨v,?_⟩
  unfold pop
  clear p h q e hb
  induction A with
  | nil => exact Nat.zero_le _
  | cons a A ih =>
    have := ih (fun b h => g b (by simp [h]))
    rw [total_cons,ite_eq_right (g _ List.mem_cons_self)]
    omega

def AtMostTwo (A : List (Box d)) :=
  ∀ i j k, Rich A i → Rich A j → Rich A k → i=j ∨ i=k ∨ j=k

theorem two_rich (p : FlareCut.Balanced A) (h : Fills A M) (q : AtMostTwo A) :
    2^d+live A ≤ A.length+M.length := by
  apply filled p _ h
  intro i j k a b c f g
  exact ((q i j k a b c).resolve_left (joint_ne f)).resolve_left (joint_ne g)

end Ternary.Hoopoe
