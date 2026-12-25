import Ternary.EgretView

/-! When the cut is close to equality, a blank cannot spend four on a line direction. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem reserve (h : Double B) (a : C B 0=0)
    (m : (C B 1=5 ∧ C B 2=7) ∨ (C B 1=7 ∧ C B 2=4)) {i j : Fin 5}
    (ex : ∃ p, Xi B p=2) (z : Xi B i=0) (n : Xi B j≠0) : Xij B i j<4 := by
  have rich (x : Fin 5) (hx : Xi B x=0) : 2≤sumI (tax B x) := by
    apply Nat.le_of_not_lt
    intro p
    have := Avocet.narrow h hx (by omega)
    obtain ⟨y,t⟩ := ex
    have e := sumI_ge (Avocet.lost B) y
    rw [Avocet.lost,ite_eq_left (Or.inr t)] at e
    omega
  have hb := blank_half h a
  have hp := Myrtle.partition B
  have t : Xij B i j ≤ sumI (tax B i) := by
    have d := sumI_ge (tax B i) j
    simpa [tax,z,n] using d
  apply Nat.lt_of_not_ge
  intro e
  have r (x) : 2*quiet B x+2*(if x=i then 1 else 0) ≤ sumI (tax B x) := by
    by_cases xz : x=i
    · subst x; simp [quiet,z]; omega
    by_cases k : Xi B x=0
    · simpa [quiet,k,xz] using rich x k
    simp [quiet,k,xz]
  have hh := Nat.le_trans (sumI_mono r) (tax_total h)
  rw [sumI_add,sumI_mul,sumI_mul,sumI_delta] at hh
  unfold blanks at hp
  omega

end Ternary.Egret
