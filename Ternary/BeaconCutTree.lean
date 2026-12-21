import Ternary.BeaconCutCoins

/-! An arbitrary, possibly adaptive, sequence of cuts. A sketch stores
only singleton-side lists at internal nodes, and nothing at a leaf. -/
namespace Ternary.BeaconCut
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Chart Lower SupportCode AuroraDense
open scoped Classical
variable {n d : Nat}


inductive Sketch : Nat → Type where
  | stop {d : Nat} : Sketch d
  | split {n : Nat} (i : Fin (n+1)) (R : List (Box n)) (A : Fin 3 → List (Box n))
      (next : Fin 3 → Sketch n) : Sketch (n+1)

def Realizes : {d : Nat} → Sketch d → List (Box d) → Prop
  | _, .stop, _ => True
  | _, .split i R A next, L =>
    R = oddSlice L i none ∧ (∀ a, A a = bin L i (.one a)) ∧
    ∀ a, Realizes (next a) (bin L i (.omitOne a))

def charge : {d : Nat} → Sketch d → (Window d → Nat) → Nat
  | _, .stop, F => chargeLeaf F
  | _, .split i R A next, F =>
    R.length + sum3 (fun a => charge (next a) (descend i a F R (A a)))

theorem sketch_bound (T : Sketch d) (L : List (Box d)) (r : Realizes T L) :
    charge T (profile L) ≤ L.length := by
  induction T with
  | stop => exact leaf_bound L
  | split i R A next ih =>
    rw [Realizes] at r
    obtain ⟨rfl,p,z⟩ := r
    rw [charge]
    have e (a) : charge (next a) (descend i a (profile L) (oddSlice L i none) (A a)) ≤
        (bin L i (.omitOne a)).length := by
      rw [p,descend_eq];exact ih a _ (z a)
    have := e 0;have := e 1;have := e 2
    have u := bin_sum L i
    simp only [sum3,singles] at u ⊢
    omega

def budget (T : Sketch d) := charge T (fun y => mass y (fun _ => 2))

theorem budget_bound {L : List (Box d)} (h : Double L) (T : Sketch d) (r : Realizes T L) :
    budget T ≤ L.length := by
  rw [budget,←root h]
  exact sketch_bound T L r

theorem test {L : List (Box d)} (h : Double L) {T : Sketch d} (r : Realizes T L)
    (enough : 2^d ≤ budget T) : 2^d ≤ L.length :=
  Nat.le_trans enough (budget_bound h T r)

def splitAt (L : List (Box (n+1))) (i : Fin (n+1))
    (next : Fin 3 → Sketch n) : Sketch (n+1) :=
  .split i (oddSlice L i none) (fun a => bin L i (.one a)) next

def twice (L : List (Box (n+2))) (i : Fin (n+2)) (j : Fin (n+1)) : Sketch (n+2) :=
  splitAt L i fun a =>
    splitAt (bin L i (.omitOne a)) j fun _ => .stop

theorem joint_bound {L : List (Box (n+2))} (h : Double L) (i : Fin (n+2)) (j : Fin (n+1)) :
    budget (twice L i j) ≤ L.length := by
  apply budget_bound h
  simp [twice,splitAt,Realizes]

end Ternary.BeaconCut
