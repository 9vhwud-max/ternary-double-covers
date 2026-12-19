import Ternary.JointSlack

/-!
# A one-step integer model at size 489

All 27 eight-dimensional rows are integral. Each, and the parent, has
a compatible rational tower satisfying the tests of FiniteProfiles.
This is a statement about necessary conditions, NOT the existence of boxes.
-/
namespace Ternary.Joint
open Chart Chart.Relax

namespace Model

def count (x : List Nat) (k : Nat) := x.getD k 0

-- Pascal multiplicity; the same denominator works for both dimensions.
def choose : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | n+1, 0 => choose n 0
  | n+1, k+1 => choose n k + choose n (k+1)

def diagonal (d : Nat) (x : List Nat) : Nat → Nat → Nat
  | 0, k => 2^k * D9 * count x k / choose d k
  | r+1, k => (diagonal d x r k + diagonal d x r (k+1)) / 3

def moments (d : Nat) (x : List Nat) (k t : Nat) :=
  diagonal d x (d - (k+t)) k

/-- Tests in every dimension down to zero. Check the top diagonal
against the histogram and all adjacencies exactly, so that integer
division in the construction cannot introduce rounding artefacts. -/
def tests (d : Nat) (x : List Nat) : Prop :=
  let h := moments d x
  x.length = d+1 ∧
  (∀ k : Fin (d+1), choose d k.val * h k.val (d-k.val) = 2^k.val * D9 * count x k.val) ∧
  h 0 0 = 2*D9 ∧
  (∀ k t : Fin d, k.val+t.val < d →
    h k.val (t.val+1) + h (k.val+1) t.val = 3*h k.val t.val) ∧
  (∀ n : Fin (d+1), 2^n.val*D9*floorSize n.val ≤ mass n.val h) ∧
  2^4*D9*606 ≤ evalPrice h 4 (fun k => [59,52,38,23,0].getD k 0) ∧
  2^6*D9*167 ≤ evalPrice h 6 (fun k => [5,5,4,3,2,1,0].getD k 0) ∧
  (∀ n : Fin (d+1), ∀ i : Fin (n.val+1), Paid h D9 n.val (pulse i.val)) ∧
  mass d h = 2^d*D9*x.sum

def parent : List Nat := [0,3,20,36,113,28,171,38,80,0]
def halves (i : Fin 9) : List Nat :=
  if i = 0 then [0,3,0,20,44,28,98,34,72,0] else [0,0,5,11,51,14,116,29,71,0]

def centre : Fin 3 → List Nat
  | 0 => [2,0,18,31,66,27,84,27,8]
  | 1 => [2,0,22,27,45,72,35,59,0]
  | _ => [2,0,20,46,14,97,22,62,0]
def ordinary : Fin 3 → List Nat
  | 0 => [0,3,15,30,55,57,62,32,8]
  | 1 => [0,3,15,50,9,101,23,61,0]
  | _ => [0,7,7,47,26,88,28,58,1]

def sections (i : Fin 9) := if i = 0 then centre else ordinary

set_option maxHeartbeats 8000000 in
private theorem parent_ok : tests 9 parent := by unfold tests; decide +kernel

set_option maxHeartbeats 8000000 in
private theorem centre_ok : ∀ v, tests 8 (centre v) := by unfold tests; decide +kernel

set_option maxHeartbeats 8000000 in
private theorem ordinary_ok : ∀ v, tests 8 (ordinary v) := by unfold tests; decide +kernel

/-- A concrete binary incidence matrix attaining the prescribed column
sums: first fill column zero, then cycle through the other eight columns. -/
def incidence (k r : Nat) (i : Fin 9) : Nat :=
  let a := count (halves 0) k
  let t := if r < a then 1 else 0
  let start := (k*r - min r a) % 8
  if i = 0 then t else if (i.val-1+8-start) % 8 < k-t then 1 else 0

def realizes (x : List Nat) (z : Fin 9 → List Nat) (e : Nat → Nat → Fin 9 → Nat) : Prop :=
  (∀ k : Fin 10, ∀ r : Fin (count x k.val),
    (∀ i, e k.val r.val i ≤ 1) ∧ sumI (e k.val r.val) = k.val) ∧
  (∀ k : Fin 10, ∀ i, sumI (fun r : Fin (count x k.val) => e k.val r.val i) = count (z i) k.val)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 9000000 in
private theorem realized : realizes parent halves incidence := by
  unfold realizes
  decide +kernel

/-- Counts u of singleton letters and v of omitted letters.
The section in letter j sees u j plus precisely the non-omitted pairs.
The explicit sum and cap conditions are included for ease of reuse. -/
def localMass (x z : List Nat) (y : Fin 3 → List Nat) (k : Nat)
    (u v : Fin 3 → Nat) : Prop :=
  let a := count x k - count z k
  let b := count z (k+1)
  sum3 u = a ∧ sum3 v = b ∧
  sum3 (fun j => count (y j) k) = a+2*b ∧
  (∀ j, count (y j) k + v j = u j + b ∧ count (y j) k ≤ a+b)

def omitted (z : List Nat) (y : Fin 3 → List Nat) (k : Nat) (j : Fin 3) : Nat :=
  let b := count z (k+1)
  let lo := fun l => b - count (y l) k
  lo j + if j=2 then b - sum3 lo else 0

def single (z : List Nat) (y : Fin 3 → List Nat) (k : Nat) (j : Fin 3) : Nat :=
  count (y j) k + omitted z y k j - count z (k+1)

def sparse (d a b c : Nat) : Prop :=
  a = 0 → (b = 5 → 2*(d-2) ≤ c) ∧ (b = 7 → d-1 ≤ c)

def child (a b c : Nat) : Prop :=
  row a b c ∧ 90 ≤ score8 a b c ∧ (score8 a b c < 98 → cheap a b) ∧
  (a=0 ∨ 94+a ≤ score8 a b c) ∧ sparse 8 a b c ∧ (a=2 → b=4 → 6 ≤ c)

def initial (x : List Nat) : Prop :=
  let a := count x 0
  let b := count x 1
  let c := count x 2
  let e := count x 3
  sparse 9 a b c ∧
  1377 ≤ 102*a + 73*b + 60*c + 12*e ∧
  2898 ≤ 285*a + 148*b + 230*c + 24*e ∧
  (a=0 → 11 ≤ b → 2898 ≤ 148*b + 84*c + 24*e)

def axes (x : List Nat) (z : Fin 9 → List Nat) (y : Fin 9 → Fin 3 → List Nat) : Prop :=
  (∀ k : Fin 10, sumI (fun i => count (z i) k.val) = k.val * count x k.val) ∧
  (∀ i, (z i).length = 10 ∧
    527 ≤ x.sum + count (z i) 6 + count (z i) 7 + count (z i) 8 + count (z i) 9 ∧
    (∀ k : Fin 10, count (z i) k.val ≤ count x k.val) ∧
    (∀ k : Fin 9, localMass x (z i) (y i) k.val
      (single (z i) (y i) k.val) (omitted (z i) (y i) k.val)) ∧
    (∀ j, child (count (y i j) 0) (count (y i j) 1) (count (y i j) 2)))

def admissible (x : List Nat) (z : Fin 9 → List Nat) (y : Fin 9 → Fin 3 → List Nat) : Prop :=
  tests 9 x ∧ (∀ i j, tests 8 (y i j)) ∧ initial x ∧ axes x z y ∧ ∃ e, realizes x z e

set_option maxHeartbeats 3000000 in
private theorem axis_ok : axes parent halves sections := by
  unfold axes localMass child row cheap sparse
  decide +kernel

theorem valid : admissible parent halves sections := by
  refine ⟨parent_ok, ?_, ?_, axis_ok, incidence, realized⟩
  · intro i j
    unfold sections
    split
    · exact centre_ok j
    · exact ordinary_ok j
  · unfold initial sparse
    decide +kernel

end Model

/-- No lower bound of 490 follows from these one-step marginal tests. -/
theorem joint_model : ∃ (x : List Nat) (z : Fin 9 → List Nat) (y : Fin 9 → Fin 3 → List Nat),
    x.sum = 489 ∧ Model.admissible x z y :=
  ⟨Model.parent, Model.halves, Model.sections, by decide +kernel, Model.valid⟩

end Ternary.Joint
