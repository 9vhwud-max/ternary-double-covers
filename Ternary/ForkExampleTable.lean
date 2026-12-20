import Ternary.ForkExampleWitness

/-! Small kernel computations of multiplicities. Only the certified
B-table is enumerated, not the actual 183-box six-dimensional list. -/
namespace Ternary.Active.Refine.Cascade.Adapt.Example
open Chart Lower Foot.Mixed

def rich (i : Fin 5) (x : Window 5) :=
  if seed i x ≠ 0 then
    if ∀ k, k ≠ i → ∃ v, Foot.Mixed.flag k (put x i (some v)) = 1 then 1 else 0
  else 0

def minimum (i : Fin 5) := if i=4 then 18 else if i=1 then 36 else 60
def minimumRich (i : Fin 5) := if i=4 then 18 else if i=1 then 36 else 24

set_option maxHeartbeats 2000000 in
theorem number : ∀ i, census 1 1 (seed i) = minimum i := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem number_rich : ∀ i, census 1 1 (rich i) = minimumRich i := by decide +kernel

theorem plentiful (i : Fin 5) : ∃ x, rich i x ≠ 0 := by
  apply Classical.byContradiction
  intro no
  have e (x) : rich i x = 0 := Classical.byContradiction fun n => no ⟨x,n⟩
  have h := number_rich i
  rw [funext e,census_const,Nat.zero_mul] at h
  unfold minimumRich at h
  split at h
  · contradiction
  split at h <;> contradiction

end Ternary.Active.Refine.Cascade.Adapt.Example
