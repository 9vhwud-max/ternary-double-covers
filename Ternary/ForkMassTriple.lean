import Ternary.ForkMass

namespace Ternary.Active.Refine.Cascade.ForkCount
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)}

noncomputable def dense (L : List (Box d)) (x : Window d) :=
  if 3 ≤ meet L x then 1 else 0

theorem triple (cov : Double L) (five : Five L) :
    3 * census 1 1 (marked L) ≤ 2 * census 1 1 (lit L) + 3 * census 1 1 (dense L) ∧
    5 * census 1 1 (marked L) ≤ 5 * census 1 1 (lit L) + census 1 1 (dense L) := by
  have t (x) : meet L x ≤ 2 * lit L x + 3 * dense L x ∧
      2 * lit L x ≤ gap L x + 2 * dense L x := by
    have a := deg_cap five x
    have b := meet_bound cov x
    rcases (show meet L x=0 ∨ meet L x=1 ∨ meet L x=2 ∨ meet L x=3 ∨
        meet L x=4 ∨ meet L x=5 by omega) with e|e|e|e|e|e <;>
      simp [lit,dense,gap,e] <;> omega
  have a := census_mono 1 1 (fun x => (t x).1)
  have b := census_mono 1 1 (fun x => (t x).2)
  rw [census_add,census_mul,census_mul] at a b
  have := pay cov five
  have := (moments cov five).1
  constructor <;> omega

theorem integrated (cov : Double L) (five : Five L) :
    600 * 4^d + 10 * census 1 1 (cash L) + 2 * census 1 1 (tiedPay L) +
      90 * census 1 1 (rest L) ≤
    600 * (2^d * L.length) + 144 * census 1 1 (lit L) +
      150 * census 1 1 (elsewhere L) := by
  have := spill cov five
  have := combined cov five
  omega

end Ternary.Active.Refine.Cascade.ForkCount
