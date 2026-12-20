import Ternary.ForkPriceTable
import Ternary.CrossRisk

/-! Five crossing-dividend failures in one actual island, not just
in the same cover. No deficit hypothesis on this particular island. -/
namespace Ternary.Active.Refine.Cascade.Crossing.Test
open Chart Lower Foot.Mixed
open scoped Classical

private theorem rooted {d : Nat} {L : List (Box d)} {a : Window d} {i : Fin d}
    (hole : count L a = 0) (s : serves L i a) : ∃ K, Island L K a i := by
  let K (x) := if Walk L a x then 1 else 0
  have m (x) : K x ≠ 0 → Walk L a x := by
    intro h
    unfold K at h
    split at h
    · assumption
    contradiction
  have v (x j) (p : serves L j x) (u) :
      Walk L a (put x j u) ↔ Walk L a x := by
    constructor
    · intro t
      have h := Walk.step t (keep p u) (axis x j)
      rwa [put_twice,put_back] at h
    exact fun t => .step t p u
  have b (x) : K x ≤ 1 := by unfold K; split <;> decide
  have e (x) (p : K x ≠ 0) := (fixed_outside s (m x p)).1
  exact ⟨K,b,fun x j p u => by simp [K,v x j p u],ite_eq_left .here,hole,s,m,e,
    size_bound _ _ _ b e⟩

def w (i : Fin 5) : Window 6 := (none,point i)
def root : Fin 6 := (0 : Fin 5).succ

theorem service (j : Fin 5) : serves realCover j.succ (w j) :=
  tail_serves j (point j) (Adapt.Example.seed_iff.mp (seeds j)).2.2

theorem alone (j : Fin 5) : Lone realCover root j.succ (w j) := by
  obtain ⟨s,z,r⟩ := Adapt.Example.seed_iff.mp (seeds j)
  exact ⟨(realStar _).trans z,(tail_odd j _).mpr r,fun k _ => Adapt.Example.single z s r k⟩

theorem connected {K} (cl : ClosedOn realCover K) (j : Fin 5) : K (w j) = K (w 0) := by
  have q (i : Fin 5) (v : Fin 3) : K (none,put (point i) i (some v)) = K (w i) :=
    cl _ _ (service i) (some v)
  have e3 : K (w 3) = K (w 0) := (q 3 0).symm.trans (q 0 0)
  have e4 : K (w 4) = K (w 0) := (q 4 1).symm.trans ((q 3 1).trans e3)
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with e|e|e|e|e <;> subst j
  · rfl
  · exact (q 1 0).symm.trans ((q 4 0).trans e4)
  · exact (q 2 0).symm.trans (q 0 0)
  · exact e3
  exact e4

variable {K : Window 6 → Nat} (s : Island realCover K (w 0) root)
include s

theorem member_all (i : Fin 5) : K (w i) = 1 := (connected s.closed i).trans s.root

theorem used_iff (k : Fin 6) : Used realCover K k ↔ k ≠ 0 := by
  cases k using Fin.cases with
  | zero =>
    have no : ¬ Used realCover K 0 :=
      fun t => Nat.ne_of_lt (realStrict 0) (same_rank s t).symm
    simp [no]
  | succ i =>
    exact ⟨fun _ => Fin.succ_ne_zero _,fun _ => ⟨_,by rw [member_all s i]; decide,service i⟩⟩

theorem ledger (i : Fin 5) : incomeAt realCover K i.succ (w i) = bill i := by
  have e : omitOne realCover K i.succ = kept i := by
    funext k
    simp only [omitOne,kept,used_iff s]
  unfold incomeAt
  rw [e]
  exact (exact_line i (point i)).trans (table i)

theorem simultaneous (i : Fin 5) : Deep realCover K root i.succ (w i) := by
  refine ⟨alone i,?_⟩
  rw [ledger s]
  exact (by decide : ∀ k, bill k < 108) i

omit s in
theorem example_island :
    Double realCover ∧ Five realCover ∧ realCover.length = 183 ∧
    ∃ M, Island realCover M (w 0) root ∧ width realCover M = 5 ∧
      ∀ i : Fin 5, M (w i) = 1 ∧ Deep realCover M root i.succ (w i) ∧
        incomeAt realCover M i.succ (w i) = bill i := by
  obtain ⟨M,q⟩ := rooted (alone 0).1 (service 0)
  refine ⟨realDouble,realFive,realSize,M,q,?_,fun i =>
    ⟨member_all q i,simultaneous q i,ledger q i⟩⟩
  simp only [width,used_iff q]
  decide

end Ternary.Active.Refine.Cascade.Crossing.Test
