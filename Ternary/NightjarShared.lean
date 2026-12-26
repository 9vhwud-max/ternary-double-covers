import Ternary.NightjarMinimal

/-! Common ordinary points give extra positive multiplicity at their actual base patterns. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

/-- Distinct Boolean patterns where some common point forces both
ordinary boxes to have that very same base pattern. -/
def Shared (A : List (Box d)) (r : Point d) (m : Word Bool d) :=
  ∃ x, 0 < tally A x ∧ ∀ b ∈ A, hit b x = 1 → base r b = m

noncomputable def bonus (A : List (Box d)) (r : Point d) (m : Word Bool d) :=
  if Shared A r m then 1 else 0

theorem shared_pay {A M : List (Box d)} (h : DawnMix.Mixed A M) (r : Point d)
    (m : Word Bool d) : bonus A r m ≤ gap (tag A M) r m := by
  unfold bonus
  split
  next e =>
    obtain ⟨x,u,v⟩ := e
    have c : tally A x = 2 := by have := h x;omega
    have b : tally A x ≤ headways (tag A M) r m := by
      change total A (fun b => hit b x) ≤ _
      rw [headways,tag,Lapwing.join_sum,Lapwing.map_sum]
      refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      apply total_le
      intro z j
      rcases Murre.hit_cases z x with k|k
      · rw [k];omega
      · rw [k,← v z j k]
        have t : 0 < bid r (base r z) (z,false) := by
          simpa [bid,price] using base_bid r z
        rw [pos,ite_eq_left t]; exact Nat.le_refl _
    unfold gap
    omega
  next => exact Nat.zero_le _

theorem minimum (A : List α) (f : α → Nat) (p : 0 < A.length) :
    ∃ a ∈ A, ∀ b ∈ A, f a ≤ f b := by
  induction A with
  | nil => simp at p
  | cons z A ih =>
    cases A with
    | nil => exact ⟨z,by simp,by simp⟩
    | cons x X =>
      obtain ⟨a,t,h⟩ := ih (by simp)
      by_cases k : f z ≤ f a
      · refine ⟨z,List.mem_cons_self,fun b m => ?_⟩
        rcases List.mem_cons.mp m with rfl|e
        · exact Nat.le_refl _
        · exact Nat.le_trans k (h b e)
      · refine ⟨a,List.mem_cons_of_mem z t,fun b m => ?_⟩
        rcases List.mem_cons.mp m with rfl|e
        · omega
        · exact h b e

theorem exists_shared (A : List (Box d)) (r : Point d) (p : 0 < A.length) :
    ∃ m, Shared A r m := by
  obtain ⟨a,j,k⟩ := minimum A (fun b => pop (base r b)) p
  obtain ⟨x,u,v⟩ := base_point a r
  refine ⟨pattern r x,x,?_,?_⟩
  · have e : hit a x ≤ tally A x := member_le j (fun b => hit b x)
    omega
  · intro b t w
    apply (pattern_le r x b w).2
    rw [v]
    exact k b t

end Ternary.Nightjar
