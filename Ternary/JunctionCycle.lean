import Ternary.JunctionMasks
import Ternary.HubBoxCube
import Ternary.HubExSharp

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

theorem cost3 (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c) {D : List (Box d)}
    (catalogue : Represents L x b c D) :
    cycles L x b ≤ 3*D.length := by
  have r := sumI_mono fun i => sumI_mono fun j => sumI_mono fun k =>
    represented cov w p n rb rc qb qc catalogue i j k
  have m := total_le D _ (fun _ => 3) fun t _ => capacity3 cov w p n rb rc qb qc t
  rw [total_const] at m
  simp only [sumI_swap] at r
  exact Nat.le_trans r m

theorem inventory (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c) {D : List (Box d)}
    (catalogue : Represents L x b c D) :
    3 ≤ D.length ∧ 5 + Junction.rigid L x ≤ 2*D.length ∧
    (18 < Junction.bill L x → 5 ≤ D.length ∧ cycles L x b = 15) := by
  have q := cost3 cov w p n rb rc qb qc catalogue
  have h := cycle_score cov w p n rb rc qb qc
  rw [rigidity cov w p n]
  refine ⟨by omega,by omega,fun e => ?_⟩
  have := (extreme cov w p e rb rc qb qc).1
  omega

private theorem dedup {α : Type} (A : List α) :
    ∃ B : List α, B.Nodup ∧ ∀ t, t ∈ B ↔ t ∈ A := by
  induction A with
  | nil => exact ⟨[],by simp⟩
  | cons b A ih =>
    obtain ⟨B,n,h⟩ := ih
    by_cases m : b ∈ B
    · refine ⟨B,n,fun t => ?_⟩
      simp only [List.mem_cons,←h]
      grind
    refine ⟨b::B, List.nodup_cons.mpr ⟨m,n⟩,?_⟩
    simp [h]

theorem extra_list (cov : Double L) (w : Five L) (p : Centre L x b c)
    (n : rich L x = 5) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c) :
    ∃ D : List (Box d), D.Nodup ∧ (∀ t ∈ D, Extra L x b c t) ∧ 3 ≤ D.length ∧
      (18 < Junction.bill L x → 5 ≤ D.length) := by
  obtain ⟨D,nodup,mem⟩ := dedup (L.filter (fun t => decide (Extra L x b c t)))
  simp only [List.mem_filter,decide_eq_true_eq] at mem
  have r : Represents L x b c D :=
    fun t h => ⟨t,(mem t).mpr ⟨h.1,h⟩,fun _ => Iff.rfl⟩
  have m := inventory cov w p n rb rc qb qc r
  exact ⟨D,nodup, fun t ht => ((mem t).mp ht).2,m.1,fun g => (m.2.2 g).1⟩

theorem repriced : Junction.bill HubEx.L HubEx.center ≤ 18 := by
  apply Nat.le_of_not_lt;intro u
  have v := extreme HubEx.double HubEx.cap HubEx.pair u
    (HubEx.regularAt _) (HubEx.regularAt _) HubEx.light.1 HubEx.light.2
  have := HubEx.sharp.2.1
  omega

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
