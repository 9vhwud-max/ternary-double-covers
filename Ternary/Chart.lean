import Ternary.Lower

/-! Coordinates, projections, and discrete scores for the triangle bound. -/
namespace Ternary.Chart
open Lower

variable {d : Nat} {α : Type}

def axis : {n : Nat} → Word α n → Fin n → α
  | 0, _ => Fin.elim0
  | _+1, x => Fin.cases (motive := fun _ => α) x.1 (axis x.2)

def put : {n : Nat} → Word α n → Fin n → α → Word α n
  | 0, _ => Fin.elim0
  | n+1, x => Fin.cases (motive := fun _ => α → Word α (n+1))
      (fun a => (a, x.2)) (fun i a => (x.1, put x.2 i a))

def sumI : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + sumI (n := n) (fun i => f i.succ)

def sum3 (f : Fin 3 → Nat) := f 0 + f 1 + f 2

def isPair : Side → Nat
  | .one _ => 0
  | .omitOne _ => 1

def diff : Side → Side → Nat
  | .omitOne a, .omitOne b => if a = b then 0 else 1
  | _, _ => 0

def units (L : List (Box d)) (c : Window d) :=
  L.filter fun b => decide (vol c b = 1)

def edges (L : List (Box d)) (c : Window d) (i : Fin d) :=
  L.filter fun b => decide (vol c b = 2 ∧ isPair (axis b i) = 1)

def child (c : Window d) (i : Fin d) (v : Fin 3) := put c i (some v)

def sliceEdges (E : List (Box d)) (i : Fin d) (v : Fin 3) :=
  E.filter fun b => decide ((axis b i).hit v = 1)

def prodAt (U : List (Box d)) (i : Fin d) : Nat :=
  match U with
  | [a,b] => diff (axis a i) (axis b i)
  | _ => 0

def prodN (U : List (Box d)) := sumI (prodAt U)

def pay (U : List (Box d)) (i : Fin d) (g : Nat) :=
  if U.length = 2 then U.length * (prodAt U i + 2*g)
  else 2 * total U (fun b => isPair (axis b i))

def incident (U : List (Box d)) := total U (fun b => 2*pairs b + 1)

theorem sumI_add (f g : Fin d → Nat) :
    sumI (fun i => f i + g i) = sumI f + sumI g := by
  induction d with
  | zero => rfl
  | succ n ih => simp only [sumI, ih]; omega

theorem sumI_mono {f g : Fin d → Nat} (h : ∀ i, f i ≤ g i) : sumI f ≤ sumI g := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [sumI, sumI]; exact Nat.add_le_add (h 0) (ih fun i => h i.succ)

theorem sumI_mul (r : Nat) (f : Fin d → Nat) :
    sumI (fun i => r * f i) = r * sumI f := by
  induction d with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI, ih, Nat.mul_add]

theorem sumI_zero (d : Nat) : sumI (fun _ : Fin d => 0) = 0 := by
  induction d <;> simp_all [sumI]

theorem sumI_delta (i : Fin d) : sumI (fun j => if j = i then 1 else 0) = 1 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [sumI, sumI_zero, Fin.succ_ne_zero]
    · simp [sumI, ih, Ne.symm (Fin.succ_ne_zero i)]

theorem sumI_pairs (b : Box d) : sumI (fun i => isPair (axis b i)) = pairs b := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [sumI, axis, Fin.cases_zero, Fin.cases_succ, ih, pairs]
    cases b.1 <;> simp [isPair, Nat.add_comm]

end Ternary.Chart
