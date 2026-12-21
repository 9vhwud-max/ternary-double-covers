import Ternary.SurgePay

namespace Ternary.Aurora
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
set_option maxHeartbeats 4000000

variable {d : Nat}
abbrev Band (d : Nat) := Fin d → Nat

def hits (M : Band d) (x : Window d) :=
  sumI fun j => if axis x j = none then M j else 0

def step4 (f : Nat → Nat) (k : Nat) := f (k+1) + 3*f k

def walk4 : Nat → (Nat → Nat) → Nat → Nat
  | 0,f => f
  | n+1,f => walk4 n (step4 f)

theorem silent (M : Band d) {i : Fin d} (a : M i = 0) (x : Window d) (u : Cut) :
    hits M (put x i u) = hits M x := by
  unfold hits;apply congrArg sumI;funext j
  by_cases e : i=j
  · subst j;simp [a]
  rw [axis_put_other _ _ _ _ e]

theorem plusOne (M : Band d) {i : Fin d} (a : M i = 1) (x : Window d) (u : Fin 3) :
    hits M (put x i none) = hits M (put x i (some u)) + 1 := by
  have e (j) : (if axis (put x i none) j = none then M j else 0) =
      (if axis (put x i (some u)) j = none then M j else 0) + (if j=i then 1 else 0) := by
    by_cases q : j=i
    · subst j;simp [axis_put_self,a]
    simp [q,axis_put_other _ _ _ _ (Ne.symm q)]
  unfold hits;rw [funext e,sumI_add,sumI_delta]

def Frozen (M : Band d) (g : Window d → Nat → Nat) :=
  ∀ i, M i = 1 → ∀ x u, g (put x i u) = g x

/-- Average one block without reordering any coordinates of the cover.
Only the test function g must ignore the marked directions. -/
theorem integrate (s : Nat) (M : Band d) (b : ∀ i, M i ≤ 1)
    (size : sumI M = s) (g : Window d → Nat → Nat) (fix : Frozen M g) :
    4^s * census 1 1 (fun x => g x (hits M x)) =
      census 1 1 (fun x => walk4 s (g x) 0) := by
  induction s generalizing M g with
  | zero =>
    have no (i) : M i = 0 := by have := sumI_ge M i;omega
    have z (x) : hits M x = 0 := by simp [hits,no,sumI_zero]
    simp only [z,walk4,Nat.pow_zero,Nat.one_mul]
  | succ n ih =>
    obtain ⟨i,hi⟩ : ∃ i, M i = 1 := by
      apply Classical.byContradiction; intro a
      have z : M = fun _ => 0 := by
        funext j;have : M j ≠ 1 := fun r => a ⟨j,r⟩
        have := b j;omega
      rw [z,sumI_zero] at size;omega
    let R := fun j => if j=i then 0 else M j
    have e (j) : M j = R j + (if j=i then 1 else 0) := by
      by_cases q : j=i <;> simp [R,q,hi]
    have r : sumI R = n := by
      rw [funext e,sumI_add,sumI_delta] at size;omega
    have rb (j) : R j ≤ 1 := by have := b j;have := e j;omega
    have same (x : Window d) (v : Fin 3) : hits M (put x i (some v)) = hits R x := by
      rw [←silent R (i:=i) (by simp [R]) x (some v)]
      unfold hits;apply congrArg sumI;funext j
      by_cases q : j=i
      · subst j;simp [axis_put_self]
      simp [R,q]
    have f : Frozen R (fun x => step4 (g x)) := by
      intro j t x u
      have l : M j = 1 := by have := b j;have := e j;omega
      exact congrArg step4 (fix j l x u)
    have point : allAt i (fun x => g x (hits M x)) =
        fun x => step4 (g x) (hits R x) := by
      funext x
      simp only [allAt,sum4,sum3,fix i hi,plusOne M hi x 0,same,step4]
      omega
    rw [Nat.pow_succ,Nat.mul_assoc,←average i,point]
    exact ih R rb r _ f

end Ternary.Aurora
