import Ternary.CometPlaneTree

/-! The peeling recursion characterizes the exact parity-only minimum,
not just an improved but potentially incomplete necessary condition. -/
namespace Ternary.CometPlane
open Active Chart Lower SupportCode AuroraDense BeaconCut
open scoped Classical
variable {n d k : Nat}
set_option maxHeartbeats 3000000


def Search : Nat → (Window d → Nat) → Prop
  | 0, _ => True
  | m+1, q => ∃ y, q y % 2 = 1 ∧ ∀ b, oddHit y b = 1 → Search m (scar q b)

theorem complete (q : Window d → Nat) (m : Nat) : Search m q ↔ Cert q m := by
  induction m generalizing q with
  | zero =>
    constructor
    · intro _ L _;exact Nat.zero_le _
    · intro _;trivial
  | succ m ih =>
    rw [Search]
    constructor
    · rintro ⟨y,p,h⟩
      exact peel p (fun b e => (ih _).mp (h b e))
    intro h
    have z : ∃ y, q y % 2 = 1 := by
      apply Classical.byContradiction;intro no
      have c : Rep q [] := by
        intro y
        have u : q y % 2 ≠ 1 := fun p => no ⟨y,p⟩
        change q y % 2 = 0
        omega
      have := h _ c;contradiction
    obtain ⟨y,p⟩ := z
    refine ⟨y,p,fun b _ => (ih _).mpr ?_⟩
    intro L r
    have s : Rep q (b::L) := by
      intro t
      have a := r t
      unfold scar count at a
      unfold count
      rw [total_cons]
      omega
    exact Nat.le_of_succ_le_succ (h _ s)

theorem allPivots {q : Window d → Nat} (p : Cert q (k+1)) :
    (∃ y, q y % 2 = 1) ∧ ∀ b : Box d, Search k (scar q b) := by
  have e := (complete q (k+1)).mpr p
  rw [Search] at e
  obtain ⟨y,h,_⟩ := e
  refine ⟨⟨y,h⟩,fun b => (complete _ _).mpr ?_⟩
  intro L r
  have s : Rep q (b::L) := by
    intro t
    have a := r t
    unfold scar count at a
    unfold count
    rw [total_cons]
    omega
  exact Nat.le_of_succ_le_succ (p _ s)

end Ternary.CometPlane
