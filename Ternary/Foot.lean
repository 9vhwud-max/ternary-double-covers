import Ternary.IslandBudget
import Ternary.Corner

/-! An edge bound on a single physical box. All marked directions have
even parity along every line. There is no restriction on ambient dimension. -/
namespace Ternary.Active.Refine.Foot
open Lower Chart SupportCode
variable {d : Nat}

/-- Twice the sum of the popcounts of 0,...,n-1; one byte per n from 0 to 32. -/
def cap (n : Nat) : Nat := (0xa0968e868078726c68605a54504a46424038322c28221e1a18120e0a0804020000 >>> (8*n)) &&& 255

set_option maxHeartbeats 800000 in
theorem merge {a b : Nat} (h : a+b ≤ 32) :
    cap a + cap b + 2*min a b ≤ cap (a+b) := by
  have e : ∀ i j : Fin 33, i.val+j.val ≤ 32 →
      cap i.val + cap j.val + 2*min i.val j.val ≤ cap (i.val+j.val) := by decide +kernel
  exact e ⟨a,by omega⟩ ⟨b,by omega⟩ h

theorem short {n : Nat} (h : n ≤ 10) : cap n ≤ 3*n := by
  have e : ∀ i : Fin 11, cap i.val ≤ 3*i.val := by decide +kernel
  exact e ⟨n,by omega⟩

theorem chord {n : Nat} (lo : 6 ≤ n) (hi : n ≤ 32) : 13*cap n + 256 ≤ 73*n := by
  have e : ∀ i : Fin 33, 6 ≤ i.val → 13*cap i.val + 256 ≤ 73*i.val := by decide +kernel
  exact e ⟨n,by omega⟩ lo

/-- A different unordered pair of cuts for each of the six sides. -/
private theorem endpoints (s : Side) :
    ∃ x y : Cut, x ≠ y ∧ ∀ f : Cut → Nat, (∀ u, overlap u s % 2 = 0 → f u = 0) →
    sum4 f = f x + f y := by
  cases s with
  | one t =>
    refine ⟨none,some t,by decide +revert,fun f h => ?_⟩
    have a := h (some 0); have b := h (some 1); have c := h (some 2)
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl <;>
      simp [sum4,sum3,overlap,Side.hit] at * <;> omega
  | omitOne t =>
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl
    · refine ⟨some 1,some 2,by decide,fun f h => ?_⟩
      simp [sum4,sum3,h none (by decide),h (some 0) (by decide)]
    · refine ⟨some 0,some 2,by decide,fun f h => ?_⟩
      simp [sum4,sum3,h none (by decide),h (some 1) (by decide)]
    · refine ⟨some 0,some 1,by decide,fun f h => ?_⟩
      simp [sum4,sum3,h none (by decide),h (some 2) (by decide)]

def EvenEdges (g : Window d → Nat) (D : Fin d → Window d → Nat) :=
  ∀ i c, D i c ≤ g c ∧ allAt i (D i) c % 2 = 0

def ends (D : Fin d → Window d → Nat) :=
  census 1 1 (fun c => sumI (fun i => D i c))

private theorem two (s : Side) (b : Box d) (g : Window (d+1) → Nat)
    (hg : ∀ c, g c ≤ oddHit c (s,b)) :
    ∀ u, (∀ c, g (u,c) ≤ oddHit c b) ∧ (overlap u s % 2 = 0 → ∀ c, g (u,c) = 0) := by
  intro u
  have aux (c : Window d) : g (u,c) ≤ overlap u s % 2 * oddHit c b := by
    have p := hg (u,c)
    change g (u,c) ≤ overlap u s * vol c b % 2 at p
    rw [Nat.mul_mod] at p
    exact Nat.le_trans p (Nat.mod_le _ _)
  constructor
  · intro c
    have := aux c
    rcases (show overlap u s % 2 = 0 ∨ overlap u s % 2 = 1 by omega) with e|e <;>
      simp [e] at this <;> omega
  intro e c
  have := aux c
  simp [e] at this
  exact this

private theorem heads (g : Window (d+1) → Nat) {s : Side} {x y : Cut}
    (p : ∀ f : Cut → Nat, (∀ u, overlap u s % 2 = 0 → f u = 0) → sum4 f = f x + f y)
    (e : ∀ u, overlap u s % 2 = 0 → ∀ c, g (u,c) = 0) :
    census 1 1 g = census 1 1 (fun c => g (x,c)) + census 1 1 (fun c => g (y,c)) := by
  rw [←census_add,census]
  apply congrArg (census 1 1)
  funext c
  simp only [Nat.one_mul]
  exact p (fun u => g (u,c)) (fun u h => e u h c)

/-- A box meets a fibre with r free coordinates in at most 2^r odd hits. -/
theorem fibre (b : Box d) (g : Window d → Nat) (hg : ∀ c, g c ≤ oddHit c b)
    (f : Fin d → Nat) (a : Window d)
    (fix : ∀ c, g c ≠ 0 → ∀ j, f j = 0 → axis c j = axis a j) :
    census 1 1 g ≤ 2^sumI f := by
  induction d with
  | zero => exact hg ()
  | succ n ih =>
    have e := two b.1 b.2 g hg
    obtain ⟨x,y,ne,p⟩ := endpoints b.1
    have next (u : Cut) := ih b.2 (fun c => g (u,c)) (e u).1
      (fun j => f j.succ) a.2 (fun c nz j => fix (u,c) nz j.succ)
    rw [heads g p (fun u => (e u).2),sumI,Nat.pow_add]
    by_cases hz : f 0 = 0
    · have z (u : Cut) (nu : u ≠ a.1) : census 1 1 (fun c => g (u,c)) = 0 := by
        have gg (c : Window n) : g (u,c) = 0 :=
          Classical.byContradiction fun h => nu (fix (u,c) h 0 hz)
        simp only [gg,census_const,Nat.zero_mul]
      rw [hz,Nat.pow_zero,Nat.one_mul]
      by_cases ex : x = a.1
      · rw [z y (fun he => ne (ex.trans he.symm)), Nat.add_zero]; exact next x
      rw [z x ex,Nat.zero_add]; exact next y
    apply Nat.le_trans (Nat.add_le_add (next x) (next y))
    rw [←Nat.two_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (show 0<2 by decide)
      (show 1 ≤ f 0 by omega))

/-- Bisect on a physical side. Even parity pairs the marked ends across
the cut, so their number is at most twice the smaller half. -/
theorem edge_bound (b : Box d) (g : Window d → Nat) (D : Fin d → Window d → Nat)
    (hg : ∀ c, g c ≤ oddHit c b) (h : EvenEdges g D) (size : census 1 1 g ≤ 32) :
    ends D ≤ cap (census 1 1 g) := by
  induction d with
  | zero =>
    change 0 ≤ _
    exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨x,y,_,p⟩ := endpoints b.1
    have e := two b.1 b.2 g hg
    let N (u : Cut) := census 1 1 (fun c => g (u,c))
    let A (u : Cut) (i : Fin n) (c : Window n) := D i.succ (u,c)
    have ns : census 1 1 g = N x + N y := heads g p (fun u => (e u).2)
    rw [ns] at size ⊢
    have sub (u : Cut) (hu : N u ≤ 32) : ends (A u) ≤ cap (N u) :=
      ih b.2 (fun c => g (u,c)) (A u) (e u).1 (fun i c => h i.succ (u,c)) hu
    have zero (u) (hu : overlap u b.1 % 2 = 0) (c) (i) : D i (u,c) = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_trans (h i (u,c)).1 (Nat.le_of_eq ((e u).2 hu c)))
    have side (c : Window n) : D 0 (x,c) + D 0 (y,c) ≤ 2*g (x,c) ∧
        D 0 (x,c) + D 0 (y,c) ≤ 2*g (y,c) := by
      have r := (h 0 (x,c)).2
      change sum4 (fun u => D 0 (u,c)) % 2 = 0 at r
      rw [p _ (fun u hu => zero u hu c 0)] at r
      have := (h 0 (x,c)).1
      have := (h 0 (y,c)).1
      have hx := hg (x,c); have hy := hg (y,c)
      unfold oddHit at hx hy
      omega
    have cross : census 1 1 (D 0) ≤ 2*min (N x) (N y) := by
      rw [heads (D 0) p (fun u hu c => zero u hu c 0),←census_add]
      have l := census_mono 1 1 fun c => (side c).1
      have r := census_mono 1 1 fun c => (side c).2
      rw [census_mul] at l r
      unfold N
      omega
    have rest : census 1 1 (fun c => sumI (fun i : Fin n => D i.succ c)) =
        ends (A x) + ends (A y) := by
      apply heads _ p
      intro u hu c
      simp only [zero u hu c,sumI_zero]
    change census 1 1 (fun c => D 0 c + sumI (fun i : Fin n => D i.succ c)) ≤ _
    rw [census_add,rest,Nat.add_comm]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (sub x (by omega)) (sub y (by omega))) cross)
      (merge size)

end Ternary.Active.Refine.Foot
