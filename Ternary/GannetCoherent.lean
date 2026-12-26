import Ternary.GannetStrict

/-! Disjoint or coincident exceptional faces suffice, regardless of dimension. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}


/-- At a common support vertex exceptional faces agree on their free bits. -/
def Coherent (L : List (Item d)) (r : Point d) :=
  ∀ m, ∀ a∈L, ∀ u∈L, Root.agreement r a.1 ≠ 0 → Root.agreement r u.1 ≠ 0 →
    bid r m a ≠ 0 → bid r m u ≠ 0 → ∀ i, Free r a.1 i → Free r u.1 i

theorem flip_free (hi : Free r a.1 i) (m : Word Bool d) :
    bid r (other m i) a = -bid r m a := by
  have ht := structure_cell (axis r i) (axis a.1 i)
  unfold Free at hi
  rw [ite_eq_left hi] at ht
  rw [bid_there,bid_here r m i]
  cases axis m i <;> simp [ht.1,ht.2]

theorem negative_exceptional (hn : bid r m a<0) : Root.agreement r a.1≠0 := by
  intro he
  have := clean_bid he m
  omega

theorem coherent_safe (hc : Coherent L r) : Protected L r := by
  rintro m ⟨a,ha,hn⟩
  refine ⟨a,ha,hn,?_⟩
  intro i hi u hu h
  have he := negative_exceptional hn
  rcases h with ht|ht
  · exact hc m a ha u hu he (negative_exceptional ht) (by omega) (by omega) i hi
  have hf := flip_free (a:=a) hi m
  exact hc (other m i) a ha u hu he (negative_exceptional ht)
    (by omega) (by omega) i hi

theorem coherent_mixed {S M : List (Box d)} (h : DawnMix.Mixed S M)
    (hc : Coherent (tag S M) r) : 2^d + big (tag S M) r ≤ S.length+M.length :=
  mixed_safe h (coherent_safe hc)

theorem coherent_strict {B : List (Box d)} (h : Double B)
    (hc : Coherent (tag B []) r) : 2^d < B.length :=
  ordinary_safe h (coherent_safe hc)

end Ternary.Gannet
