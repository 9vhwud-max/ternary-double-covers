import Ternary.CrossIndex
import Ternary.OrbitNine

namespace Ternary.Active.Refine.Foot.Offset.Free.Cross
open Lower Chart SupportCode Carrier Dual
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
  {p : Pair d} {C : List (Pair d)}

variable {B : List (Box d)} {A : Box d → Fin d → Window d → Nat}
  {H : Nat} {g : Box d → Nat}

/-- Choose the type of payment separately at every residual window. -/
def Split (L : List (Box d)) (C : List (Pair d)) (B : List (Box d))
    (A : Box d → Fin d → Window d → Nat) :=
  ∀ x, due L x ≠ 0 →
    (∀ p, Seen L p x → p ∈ C) ∨
    (∀ i, bit L x i ≠ 0 → ∃ b ∈ B, A b i x = 1)

noncomputable def route (L : List (Box d)) (A : Box d → Fin d → Window d → Nat)
    (H : Nat) (x : Window d) (b : Box d) :=
  sumI (fun i => Orbit.ticket L A H b i x)

theorem via_boxes (cov : Double L) (r : due L x ≠ 0)
    (v : ∀ i, bit L x i ≠ 0 → ∃ b ∈ B, A b i x = 1) (H : Nat) :
    H*H * due L x ≤ 8 * total B (route L A H x) := by
  have a (i) : Orbit.price L H x * bit L x i ≤ total B (fun b => Orbit.ticket L A H b i x) := by
    by_cases e : bit L x i = 0
    · simp [e]
    obtain ⟨b,m,t⟩ := v i e
    apply Nat.le_trans _ (Orbit.item _ m)
    have p : bit L x i = 1 := by unfold bit at *; split at e <;> simp_all
    rw [Orbit.ticket,t,p,Nat.one_mul,Nat.mul_one]; exact Nat.le_refl _
  have j := sumI_mono a
  rw [sumI_mul,sumI_swap B (fun i b => Orbit.ticket L A H b i x)] at j
  have u : H*H * (deg L x - 3) ≤ total B (route L A H x) :=
    Nat.le_trans (Orbit.tangent H _) j
  have f := nz r
  have h : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  have q := Nat.mul_le_mul_left (H*H) (show due L x ≤ 8 * (deg L x - 3) by
    unfold due; omega)
  rw [Nat.mul_left_comm _ 8] at q
  omega

noncomputable def budgetMix (L : List (Box d)) (C : List (Pair d)) (B : List (Box d))
    (H : Nat) (g : Box d → Nat) :=
  H*H * (C.length + total C (slot L)) + 16 * total B g

theorem combined (cov : Double L) (r : Orbit.Legal L B A) (s : Split L C B A)
    (ok : ∀ b ∈ B, Orbit.Good A H b (g b)) :
    4 * (H*H * Cross.bill L) ≤ 2^d * budgetMix L C B H g := by
  have point (y) : H*H * due L y ≤
      H*H * (8 * total C (billAt L y)) + 8 * total B (route L A H y) := by
    by_cases h : due L y = 0
    · rw [h,Nat.mul_zero]; omega
    rcases s y h with v|v
    · have := Nat.mul_le_mul_left (H*H) (via_pairs cov h v); omega
    have := via_boxes cov h v H; omega
  have e := census_mono 1 1 point
  rw [census_mul,census_add,census_mul,census_mul,summed,census_mul,
    census_total 1 1 B (route L A H)] at e
  have f : total B (fun b => 2 * census 1 1 (fun y => route L A H y b)) ≤
      total B (fun b => 2^d * g b) :=
    total_le _ _ _ (fun b m => Orbit.budget cov r (ok b m))
  rw [total_scale,total_scale] at f
  have j := Nat.mul_le_mul_left (H*H) (cap L C)
  rw [Nat.mul_left_comm (H*H) 32,Nat.mul_left_comm (H*H) (2^d)] at j
  rw [Nat.mul_left_comm (H*H) 8] at e
  unfold Cross.bill budgetMix
  rw [Nat.mul_add (2^d),Nat.mul_left_comm (2^d) 16]
  omega

theorem required_mix (cov : Double L) (r : Orbit.Legal L B A) (s : Split L C B A)
    (ok : ∀ b ∈ B, Orbit.Good A H b (g b)) (hp : 0 < H) (v : L.length < 2^d) :
    H*H * (96*(2^d - L.length) + 288) < budgetMix L C B H g := by
  have a := Nat.mul_lt_mul_of_pos_left (strict cov v) (Nat.mul_pos hp hp)
  have j := combined cov r s ok
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_left_comm (2^d) (H*H),
    show 96*(2^d - L.length)+288 = 4 * (24*(2^d - L.length)+72) by omega,
    Nat.mul_left_comm (2^d) 4,Nat.mul_left_comm (H*H) 4]
  omega

theorem enough (cov : Double L) (r : Orbit.Legal L B A) (s : Split L C B A)
    (ok : ∀ b ∈ B, Orbit.Good A H b (g b)) (hp : 0 < H)
    (small : budgetMix L C B H g ≤ H*H*384) {D : List (Pair d)} (idx : Index L D) :
    2 * total D (Free.volume L) ≤ credit L D ∧ 2^d ≤ L.length := by
  have a : 2^d ≤ L.length := by
    apply Nat.le_of_not_lt; intro t
    have := required_mix cov r s ok hp t
    have := Nat.mul_le_mul_left (H*H) (show 384 ≤ 96*(2^d-L.length)+288 by omega)
    omega
  have u := Nat.mul_le_mul_left (2^d) a
  rw [←Nat.mul_pow,show 2*2=4 by decide] at u
  have := conservation cov idx
  exact ⟨by omega,a⟩

end Ternary.Active.Refine.Foot.Offset.Free.Cross
