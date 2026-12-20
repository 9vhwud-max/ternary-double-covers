import Ternary.ActiveCarry

/-! A local inequality for a four-by-four-by-four array of carries. -/
namespace Ternary.Active
open Lower Chart

def sum4 (g : Cut → Nat) := g none + sum3 (fun v => g (some v))

/-- On every pair of starred axes, the value is the parity of six children. -/
def Plane (T : Cut → Cut → Nat) : Prop :=
  T none none = (sum3 (fun i => T (some i) none) + sum3 (fun i => T none (some i))) % 2

private theorem few {f : Fin 3 → Nat} (h : ∀ i, f i ≤ 1) : sum3 f ≤ 3 := by
  have := h 0; have := h 1; have := h 2; simp only [sum3]; omega

private theorem line (T : Cut → Cut → Nat) (h : Plane T) (le : ∀ i j, T i j ≤ 1) :
    T none none + sum3 (fun i => T (some i) none) + sum3 (fun i => T none (some i)) ≤ 6 ∧
    (T none none + sum3 (fun i => T (some i) none) + sum3 (fun i => T none (some i))) % 2 = 0 := by
  have := few (f := fun i => T (some i) none) (fun i => le _ _)
  have := few (f := fun i => T none (some i)) (fun i => le _ _)
  unfold Plane at h
  omega

private theorem block (T : Fin 3 → Cut → Cut → Nat) (h : ∀ i, Plane (T i))
    (le : ∀ i j k, T i j k ≤ 1) :
    sum3 (fun i => T i none none) +
      sum3 (fun i => sum3 (fun j => T i (some j) none)) +
      sum3 (fun i => sum3 (fun j => T i none (some j))) ≤ 18 ∧
    (sum3 (fun i => T i none none) +
      sum3 (fun i => sum3 (fun j => T i (some j) none)) +
      sum3 (fun i => sum3 (fun j => T i none (some j)))) % 2 = 0 ∧
    sum3 (fun i => T i none none) ≤ 3 := by
  have hs := few (f:=fun i => T i none none) (fun i => le _ _ _)
  have l (i) := line (T i) (h i) (le i)
  have := l 0; have := l 1; have := l 2
  simp only [sum3] at *
  omega

private theorem block_swap (T : Fin 3 → Fin 3 → Nat) :
    sum3 (fun i => sum3 (T i)) = sum3 (fun j => sum3 (fun i => T i j)) := by
  simp only [sum3]; omega

private theorem assemble {a b c u v w : Nat}
    (x : u+a+b ≤ 18 ∧ (u+a+b)%2=0 ∧ u≤3)
    (y : v+a+c ≤ 18 ∧ (v+a+c)%2=0 ∧ v≤3)
    (z : w+b+c ≤ 18 ∧ (w+b+c)%2=0 ∧ w≤3) : u+v+w+a+b+c ≤ 31 := by
  have hp : (u+v+w)%2 = 0 := by omega
  omega

theorem grid_bound (T : Cut → Cut → Cut → Nat) (le : ∀ i j k, T i j k ≤ 1)
    (zero : ∀ i j k, T (some i) (some j) (some k) = 0)
    (x : ∀ i, Plane (fun j k => T (some i) j k))
    (y : ∀ j, Plane (fun i k => T i (some j) k))
    (z : ∀ k, Plane (fun i j => T i j (some k))) :
    sum4 (fun i => sum4 (fun j => sum4 (T i j))) ≤ 32 := by
  have hu := block (fun i j k => T (some i) j k) x (fun _ _ _ => le _ _ _)
  have hv := block (fun j i k => T i (some j) k) y (fun _ _ _ => le _ _ _)
  have hw := block (fun k i j => T i j (some k)) z (fun _ _ _ => le _ _ _)
  rw [block_swap (fun j i => T (some i) (some j) none)] at hv
  rw [block_swap (fun k i => T (some i) none (some k)),
    block_swap (fun k j => T none (some j) (some k))] at hw
  have h := assemble hu hv hw
  have := le none none none
  simp only [sum4,sum3,zero] at h ⊢
  omega

theorem square_bound (T : Cut → Cut → Nat) (le : ∀ i j, T i j ≤ 1)
    (zero : ∀ i j, T (some i) (some j) = 0) (x : Plane T) :
    sum4 (fun i => sum4 (T i)) ≤ 6 := by
  have := (line T x le).1
  simp only [sum4,sum3,zero] at this ⊢
  omega

variable {d : Nat}

def allAt (i : Fin d) (f : Window d → Nat) (c : Window d) :=
  sum4 (fun x => f (put c i x))

theorem average (i : Fin d) (f : Window d → Nat) :
    census 1 1 (allAt i f) = 4*census 1 1 f := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [census,census]
      change census 1 1 (fun t : Window n =>
        1*(f (none,t)+(f (some 0,t)+f (some 1,t)+f (some 2,t))) +
        1*((f (none,t)+(f (some 0,t)+f (some 1,t)+f (some 2,t))) +
          (f (none,t)+(f (some 0,t)+f (some 1,t)+f (some 2,t))) +
          (f (none,t)+(f (some 0,t)+f (some 1,t)+f (some 2,t))))) = _
      rw [← census_mul]
      apply congrArg (census 1 1)
      funext t
      omega
    | succ i =>
      rw [census,census]
      simp only [Nat.one_mul,census_add]
      have e (u : Cut) : census 1 1 (fun t : Window n => allAt i.succ f (u,t)) =
          4*census 1 1 (fun t => f (u,t)) := ih i (fun t => f (u,t))
      simp only [e,Nat.mul_add]

end Ternary.Active
