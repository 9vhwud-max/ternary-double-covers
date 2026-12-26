import Ternary.NightjarRoot

/-! A mixed-cover surplus depending on the number of ordinary boxes. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

theorem grant_le (A M : List (Box d)) (r : Point d) :
    maskSum d (subsidy (tag A M) r) ≤ rootPrice M r := by
  have e : priceSum (tag [] M) r = rootPrice M r := by
    rw [tag_price,show rootPrice [] r = 0 by rfl,Nat.zero_add]
  rw [← e,← budget]
  apply mask_mono
  intro m
  refine Nat.le_trans (Nat.le_of_eq ?_) (small_le (tag [] M) r m)
  rw [subsidy,small,tag,tag,Lapwing.join_sum,Lapwing.map_sum,Lapwing.map_sum]
  simp [total_const,Lapwing.map_sum]

theorem funded (A M : List (Box d)) (r : Point d) (m : Word Bool d) :
    small (tag A M) r m = small (tag A []) r m + subsidy (tag A M) r m := by
  unfold small subsidy tag
  simp only [Lapwing.join_sum,Lapwing.map_sum]
  simp [total_const]

theorem clean_masks (A M : List (Box d)) (r : Point d) (g : ∀ b ∈ M, Root.agreement r b = 0)
    (m : Word Bool d) : rev (tag A M) r m = rev (tag A []) r m := by
  have t : rev (tag [] M) r m = 0 := by
    apply no_debt
    intro b e
    simp only [tag,List.map_nil,List.nil_append,List.mem_map] at e
    obtain ⟨u,v,rfl⟩ := e
    exact g u v
  simp only [rev,tag,Lapwing.join_sum,List.map_nil,total_nil,Nat.zero_add,Nat.add_zero] at t ⊢
  rw [t,Nat.add_zero]

theorem mixed_price {A M : List (Box d)} (h : DawnMix.Mixed A M) (r : Point d)
    (g : ∀ b ∈ M, Root.agreement r b = 0) :
    2^d ≤ (2*d+3)*maskSum d (gap (tag A M) r) + M.length := by
  have a := mask_mono (spend (tag_covers h) r)
  have b := uniform_balance (tag A []) r
  rw [funext (funded A M r),funext (clean_masks A M r g),
    mask_add,flat,mask_add,mask_add,mask_add,mask_add,grow,grow,grow] at a
  have c : maskSum d (toll (gap (tag A M) r)) ≤ d * maskSum d (gap (tag A M) r) := by
    have e := shift (fun _ => 1) (gap (tag A M) r)
    simp only [Nat.one_mul] at e
    rw [e,← grow]
    apply mask_mono
    intro m
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have t := grant_le A M r
  rw [flat_price _ _ (fun a n => by rw [g a n];decide)] at t
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem mixed_gain {A M : List (Box d)} (h : DawnMix.Mixed A M) (r : Point d)
    (q : ∀ a ∈ A, Root.agreement r a ≤ 1) (g : ∀ b ∈ M, Root.agreement r b = 0) :
    A.length ≤ (2*d+4)*(A.length+M.length-2^d) := by
  have t := mixed_price h r g
  have c := surplus (tag_covers h) r
  rw [tag_price,flat_price _ _ q,
    flat_price _ _ (fun a n => by rw [g a n];decide)] at c
  rw [show A.length+M.length-2^d = maskSum d (gap (tag A M) r) by omega]
  rw [Nat.add_mul] at t ⊢
  omega

end Ternary.Nightjar
