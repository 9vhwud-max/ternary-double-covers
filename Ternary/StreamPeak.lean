import Ternary.StreamBudget

/-! A global budget for the open part of an arbitrary union of islands.
At a heavy window a rank of width h costs at most twice h, with room
for later ranks already included. -/
namespace Ternary.Active.Refine.Stream
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {r n : Nat}

variable {K : Window d → Nat} {h : Nat}

theorem pop_bound (cap : ∀ i, sumI (component L i) ≤ h) (r : Nat) (x : Window d) :
    pop L r x ≤ h := by
  by_cases e : ∃ i, rank L i = r
  · obtain ⟨i,e⟩ := e
    apply Nat.le_trans _ (cap i)
    apply sumI_mono; intro j
    unfold bit; split
    · rename_i a; simp [component,same_component (e.trans a.1.symm)]
    exact Nat.zero_le _
  have t (i) : bit L r x i = 0 := ite_eq_right fun p => e ⟨i,p.1⟩
  simp [pop,show bit L r x = fun _ => 0 from funext t,sumI_zero]

theorem clipped (L : List (Box d)) (r : Nat) (x : Window d) :
    pressure L r x ≤ 2 * pop L r x := by
  unfold pressure pop
  rw [←sumI_mul]; apply sumI_mono; intro i
  by_cases p : Uses L r i x
  · simp [bill,p,bit,p.1,p.2.1,paid]; split <;> omega
  simp [bill,p]

theorem test {B : Window d → Nat}
    (free : ∀ x, count L x ≠ 0 → 6 ≤ B x)
    (meet : ∀ r x, pressure L r x ≤ B x) : Budget L B := by
  intro r x
  by_cases z : count L x = 0
  · simp [vanishes z]
  by_cases t : quota L r x = 3
  · rw [t]; exact Nat.mul_le_mul_left _ (meet r x)
  have q : quota L r x = pop L r x := by
    have no : ¬ Star L r x := fun p => t (ite_eq_left p)
    rw [quota,ite_eq_right no] at t ⊢
    omega
  have b := Nat.mul_le_mul_left (pop L r x) (free x z)
  have a := clipped L r x
  rw [q]
  rw [Nat.mul_comm _ 6] at b
  omega

noncomputable def idle (L : List (Box d)) (x : Window d) :=
  if count L x ≠ 0 ∧ ∀ r, pressure L r x = 0 then 1 else 0

def heavy (L : List (Box d)) (x : Window d) :=
  if 4 ≤ count L x then 1 else 0

def remainder (L : List (Box d)) (h : Nat) (x : Window d) :=
  (18 - 2*h) * heavy L x

noncomputable def net (L : List (Box d)) (h : Nat) (x : Window d) :=
  allowance L x - remainder L h x - 6*idle L x

def Peak (L : List (Box d)) (E : Window d → Nat) :=
  ∀ r x, count L x = 2 → pressure L r x ≤ 6 + E x

theorem base_cost (cov : Double L) (lo : 3 ≤ h) (x : Window d) :
    net L h x + remainder L h x + 6 * idle L x = allowance L x := by
  have a : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  unfold net remainder heavy allowance idle
  split <;> split <;> omega

theorem cover_cost (cov : Double L) (lo : 3 ≤ h) (hi : h ≤ 9) (cap : ∀ i, sumI (component L i) ≤ h)
    {E : Window d → Nat} (p : Peak L E) :
    Budget L (fun x => net L h x + E x) := by
  intro r x
  by_cases z : count L x = 0
  · simp [vanishes z]
  by_cases b : ∀ s, pressure L s x = 0
  · simp [b r]
  have t : idle L x = 0 := ite_eq_right (fun u => b u.2)
  have a : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  have n := base_cost cov lo x
  rw [t] at n
  have big : 6 ≤ net L h x := by
    unfold remainder heavy allowance at n; split at n <;> omega
  have q : pressure L r x ≤ net L h x + E x := by
    by_cases e : count L x = 2
    · have := p r x e; omega
    have u := pop_bound cap r x
    have v := clipped L r x
    unfold remainder heavy allowance at n
    split at n
    · have y : 2*h ≤ 18 := by omega
      omega
    omega
  by_cases g : quota L r x = 3
  · rw [g]; exact Nat.mul_le_mul_left _ q
  have no : ¬ Star L r x := fun p => g (ite_eq_left p)
  rw [quota,ite_eq_right no] at g ⊢
  rw [show min 3 (pop L r x) = pop L r x by omega]
  have a := clipped L r x
  have := Nat.mul_le_mul_left (pop L r x) (show 6 ≤ net L h x + E x by omega)
  rw [Nat.mul_comm _ 6] at this
  dsimp only
  omega

theorem pooled (cov : Double L) (lo : 3 ≤ h) (hi : h ≤ 9) (cap : ∀ i, sumI (component L i) ≤ h)
    {E : Window d → Nat} (p : Peak L E) :
    6 * 4^d + (18 - 2*h) * census 1 1 (heavy L) + 6 * census 1 1 (idle L) ≤
      6 * (2^d * L.length) + census 1 1 E := by
  have a := global cov (cover_cost cov lo hi cap p)
  rw [census_add] at a
  have b := congrArg (census 1 1) (funext (base_cost cov lo))
  unfold remainder at b
  rw [census_add,census_add,census_mul,census_mul] at b
  have := allowance_total L
  omega

end Ternary.Active.Refine.Stream
