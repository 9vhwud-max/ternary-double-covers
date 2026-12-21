import Ternary.CrossTicket
import Ternary.BoostFloor

namespace Ternary.Active.Refine.Foot.Offset.Free.Cross
open Lower Chart SupportCode Carrier Dual
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
  {p : Pair d} {C : List (Pair d)}

noncomputable def flow (L : List (Box d)) (k : Nat)
    (f : Box d → Window d → Nat) (x : Window d) :=
  total (atPoint L x) (fun b => if k ≤ pairs b then f b x else 0)

noncomputable def takeIn (L : List (Box d)) (k : Nat) := flow L k (get L)
noncomputable def send (L : List (Box d)) (k : Nat) := flow L k (give L)

theorem marks (L : List (Box d)) (x : Window d) : units L x = atPoint L x := by
  have v {n : Nat} (c : Window n) (b : Box n) : vol c b = 1 ↔ vol c b % 2 = 1 := by
    induction n with
    | zero => simp [vol]
    | succ n ih =>
      rw [vol]
      rcases overlap_cases c.1 b.1 with h|h|h <;> rw [h]
      · simp
      · rw [Nat.one_mul]; exact ih c.2 b.2
      · omega
  simp only [units,atPoint,oddHit,v]
  rfl

theorem zero_sum (L : List (Box d)) (k : Nat) :
    census 1 1 (takeIn L k) = census 1 1 (send L k) := by
  have eval (f : Box d → Window d → Nat) :
      census 1 1 (flow L k f) =
        total L (fun b => walk 1 1 b (fun y => if k ≤ pairs b then f b y else 0)) := by
    rw [walk_total]; simp only [marks]; rfl
  unfold takeIn send
  rw [eval,eval]
  have term (b : Box d) (m : b ∈ L) :
      walk 1 1 b (fun y => if k ≤ pairs b then get L b y else 0) =
      walk 1 1 b (fun y => if k ≤ pairs b then give L b y else 0) := by
    by_cases h : k ≤ pairs b
    · simpa only [h,ite_true] using transferred m
    simp [h]
  exact Nat.le_antisymm (total_le L _ _ (fun b m => Nat.le_of_eq (term b m)))
    (total_le L _ _ (fun b m => Nat.le_of_eq (term b m).symm))

/-- Residual debt after both marks of each actual carrier have settled.
There is no charge at a hole. -/
noncomputable def due (L : List (Box d)) (x : Window d) :=
  8 * (deg L x - 3 * (count L x - 1)) - takeIn L 4 x

theorem hot (r : due L x ≠ 0) : Hot L x := by unfold due at r; unfold Hot; omega

theorem nz (r : due L x ≠ 0) : count L x ≠ 0 := by
  have h := hot r
  intro e
  have t (i) : bit L x i = 0 := by simp [bit,e]
  simp [Hot,deg,funext t,sumI_zero] at h

theorem large (cov : Double L) (r : due L x ≠ 0) : 4 ≤ deg L x := by
  have a := hot r; have p := nz r
  have z : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  unfold Hot at a; omega

theorem long (cov : Double L) (r : due L x ≠ 0) (s : First L p x) :
    9 ≤ pairs p.1 + pairs p.2 := by
  have a := physical cov (first_mem s).1
  have b := physical cov (first_mem s).2
  have h := large cov r
  apply Nat.le_of_not_lt; intro small
  have t := hot r
  unfold Hot at t
  have n := nz r
  have par : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  have len : count L x = 2 := by omega
  obtain ⟨T,e,m⟩ := s
  have q : atPoint L x = [p.1,p.2] := by
    rw [e]
    rw [←point_size,e,List.length_cons] at len
    obtain ⟨z,g⟩ := List.length_eq_one_iff.mp (show T.length = 1 by omega)
    subst T; simp at m; rw [m]
  have w := receipt cov q (.inr ⟨by omega,by omega⟩)
  have v : takeIn L 4 x = get L p.1 x + get L p.2 x := by
    simp [takeIn,flow,q,show 4 ≤ pairs p.1 by omega,show 4 ≤ pairs p.2 by omega,
      total_cons,total_nil]
  unfold due at r; rw [v] at r; omega

end Ternary.Active.Refine.Foot.Offset.Free.Cross
