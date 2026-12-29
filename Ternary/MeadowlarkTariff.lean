import Ternary.MeadowlarkSteps

/-! Nonpoint prices in dimensions one and two. -/
namespace Ternary.Meadowlark
open Lower Chart
set_option maxHeartbeats 3590000
set_option maxRecDepth 4096

open Chart.Step
variable {d : Nat} {L : List (Box d)}
/-- Any rank price dominating a nonpoint layer bid. -/
theorem tariff (h : StarLit L) (f : List Nat) (g : Nat → Nat)
    (D k : Nat) (kpos : 0 < k) (a : coeff f 0=0)
    (b : ∀ i : Fin (d+1), Goosander.budget d (coeff f) i.val ≤ k*g i.val)
    (e : k*D ≤ allWeight d (fun t => 50400*coeff f t) 0) :
    D ≤ total L (fun x => g (pairs x)) := by
  have ht := total_le L (fun x => Goosander.budget d (coeff f) (pairs x))
    (fun x => k*g (pairs x)) (fun x _ => b ⟨_,Nat.lt_succ_of_le (pairs_le x)⟩)
  rw [total_scale] at ht
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans e (Nat.le_trans (layer (coeff f) a h) ht)) kpos

theorem one_price {L : List (Box 1)} (h : StarLit L) :
    6 ≤ total L (fun x => if pairs x=0 then 3 else 2) :=
  tariff h [0,1] (fun n => if n=0 then 3 else 2) 6 8400
    (by decide) rfl (by decide +kernel) (by decide +kernel)

theorem two_price {L : List (Box 2)} (h : StarLit L) :
    18 ≤ total L (fun x => if pairs x=1 then 4 else 3) :=
  tariff h [0,1] (fun n => if n=1 then 4 else 3) 18 16800
    (by decide) rfl (by decide +kernel) (by decide +kernel)

theorem one {L : List (Box 1)} (h : StarLit L) : 2 ≤ L.length := by
  have e := Nat.le_trans (one_price h) (total_le _ _ (fun _ => 3) (by intro x _;split <;> omega))
  rw [total_const] at e
  omega

theorem two {L : List (Box 2)} (h : StarLit L) : 5 ≤ L.length := by
  have e := Nat.le_trans (two_price h) (total_le _ _ (fun _ => 4) (by intro x _;split <;> omega))
  rw [total_const] at e
  omega

end Ternary.Meadowlark
