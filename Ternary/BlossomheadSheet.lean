import Ternary.BlossomheadNet

/-! Separate the regular revenue and the signed totals of the active classes. -/
namespace Ternary.Blossomhead
open Lower Chart
set_option maxHeartbeats 4980000
set_option maxRecDepth 4986

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

variable {β : Type}

theorem exchange (A : List α) (B : List β) (f : α → β → Int) :
    zsum A (fun a => zsum B (f a)) = zsum B (fun b => zsum A (fun a => f a b)) := by
  induction A with
  | nil =>
    change 0 = zsum B (fun _ => 0)
    induction B with
    | nil => rfl
    | cons b B ih => rw [zsum_cons,Int.zero_add,← ih]
  | cons a A ih =>
    simp only [zsum_cons,zsum_plus,ih]

theorem one_pool (r : Point d) (m : Word Bool d) (ha : a ∈ L) :
    (money r m a : Int) + zsum (fans r L) (fun D => entry r m D a) = bid r m a := by
  have hn := fan_nodup r L
  have ht : Root.agreement r a.1 ≠ 0 → Free r a.1 ∈ fans r L :=
    fun h => fan_mem.mpr ⟨a,ha,h,rfl⟩
  have off (A : List (Fan d))
      (h : ∀ D ∈ A, ¬(Root.agreement r a.1 ≠ 0 ∧ Free r a.1 = D)) :
      zsum A (fun D => entry r m D a) = 0 := by
    induction A with
    | nil => rfl
    | cons D A ih =>
      rw [zsum_cons,entry,ite_eq_right (h D (by simp)),Int.zero_add]
      exact ih fun u hu => h u (by simp [hu])
  by_cases h : Root.agreement r a.1 = 0
  · rw [money,ite_eq_left h,Int.toNat_of_nonneg (clean_bid h m),
        off _ (fun _ _ e => e.1 h),Int.add_zero]
  rw [money,ite_eq_right h,Int.natCast_zero,Int.zero_add]
  have hm := ht h
  suffices ∀ B : List (Fan d), B.Nodup → Free r a.1 ∈ B →
      zsum B (fun D => entry r m D a) = bid r m a from this _ hn hm
  intro B
  induction B with
  | nil => simp
  | cons D B ih =>
    intro nd hb
    rw [List.nodup_cons] at nd
    rw [zsum_cons]
    by_cases e : Free r a.1 = D
    · rw [entry,ite_eq_left ⟨h,e⟩,off _ (fun u hu t => nd.1 ((t.2.symm.trans e) ▸ hu)),
        Int.add_zero]
    rw [entry,ite_eq_right (fun t => e t.2),Int.zero_add]
    exact ih nd.2 ((List.mem_cons.mp hb).resolve_left e)

theorem balance_sheet (h : Covers L) (r : Point d) (m : Word Bool d) :
    (revenue L r m : Int) + zsum (fans r L) (net L r m) = 2 := by
  unfold revenue net
  rw [← zsum_cast,exchange,← zsum_plus]
  calc
    _ = zsum L (bid r m) := by
      apply Int.le_antisymm
      · exact zsum_le fun _ ha => Int.le_of_eq (one_pool r m ha)
      exact zsum_le fun _ ha => Int.le_of_eq (one_pool r m ha).symm
    _ = 2 := bid_total h r m

end Ternary.Blossomhead
