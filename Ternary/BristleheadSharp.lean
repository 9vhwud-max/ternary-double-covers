import Ternary.BristleheadRows

/-! An exponential gap between the cheapest possible root on this boundary and the cover threshold. -/
namespace Ternary.Bristlehead
open Lower Chart
set_option maxHeartbeats 3220000
set_option maxRecDepth 4096

open Greylag Rosella Piculet Yellowhammer Seedeater Tapaculo Guira
variable {n k : Nat} {R : List (Row (Fin n))}
theorem stars (r : Packet R k) (i : Fin n) :
    Oropendola.price R [(i,none)]+2*7^k≤2^(n-1) := by
  have := Oropendola.single r.clash i
  have w := r.cheap i
  rw [r.count,Nat.pow_succ] at w
  omega

theorem sharp (r : Packet R k) :
    Minimum (Oropendola.price R) (2^n+7^(k+1)-1) := by
  rw [←r.count]
  exact clean_min r.clash (fun _ a => (r.rows _ a).1) (fun _ a => (r.rows _ a).2)

theorem same (r : Packet R k) {q : Crane.Cuts n → Nat}
    (e : Coheres (Oropendola.price R) q) (i : Fin n) :
    q [(i,none)]=Oropendola.price R [(i,none)] := by
  have a := Twite.regular r.clash
  have w : Seabird.Boundary q (Oropendola.price R) :=
    fun X s l t => Nat.le_of_eq (e.2 X s l t).symm
  exact Nat.le_antisymm
    (Seabird.starred e.1 a w (by simp [Valid]) ⟨i,List.mem_cons_self⟩)
    (Seabird.starred a e.1 (boundary e) (by simp [Valid]) ⟨i,List.mem_cons_self⟩)

theorem exponential (h : 7*(k+1)≤n) :
    ∃ p : Crane.Cuts n → Nat, Twite.Regular p ∧ p []=2^n+7^(k+1) ∧
      Minimum p (2^n+7^(k+1)-1) ∧
      ∀ q, Coheres p q → ∀ i, q [(i,none)]+2*7^k≤2^(n-1) := by
  obtain ⟨R,a⟩ := system h
  refine ⟨Oropendola.price R,Twite.regular a.clash,by rw [Oropendola.root a.clash,a.count],
    sharp a,?_⟩
  intro q e i
  rw [same a e i];exact stars a i

end Ternary.Bristlehead
