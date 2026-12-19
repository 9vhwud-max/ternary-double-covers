import Ternary.Slice

/-!
# The three sections of a coordinate have a shared support table

Boolean words index exact pair supports; the false branch at a coordinate
counts singleton occurrences and the true branch counts pair occurrences.
No symmetry of the support table or integrality of its averages is assumed.
-/
namespace Ternary.Joint
open Lower Chart

variable {d : Nat}

def maskSum : (n : Nat) → (Word Bool n → Nat) → Nat
  | 0, f => f ()
  | n+1, f => maskSum n (fun m => f (false,m)) + maskSum n (fun m => f (true,m))

def pop : {n : Nat} → Word Bool n → Nat
  | 0, _ => 0
  | _+1, m => if m.1 then pop m.2 + 1 else pop m.2

def insert (i : Fin (d+1)) (b : Bool) (m : Word Bool d) := extendAt m i b

def zero : (d : Nat) → Word Bool d
  | 0 => ()
  | d+1 => (false,zero d)

def matchBit (s : Side) (b : Bool) := if isPair s = b.toNat then 1 else 0

def atom : {n : Nat} → Box n → Word Bool n → Nat
  | 0, _, _ => 1
  | _+1, x, m => matchBit x.1 m.1 * atom x.2 m.2

def freq (L : List (Box d)) (m : Word Bool d) := total L (fun x => atom x m)

theorem mask_add (f g : Word Bool d → Nat) :
    maskSum d (fun m => f m + g m) = maskSum d f + maskSum d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [maskSum, ih]
    omega

@[simp] theorem mask_zero (d : Nat) : maskSum d (fun _ => 0) = 0 := by
  induction d <;> simp_all [maskSum]

theorem mask_single (x : Box d) (w : Nat → Nat) :
    maskSum d (fun m => atom x m * w (pop m)) = w (pairs x) := by
  induction d generalizing w with
  | zero => simp [maskSum, atom, pop, pairs]
  | succ d ih =>
    rw [maskSum]
    cases h : x.1
    · simpa [atom, h, matchBit, isPair, pairs, pop] using ih x.2 w
    · simpa [atom, h, matchBit, isPair, pairs, pop] using ih x.2 (fun k => w (k+1))

theorem profile (L : List (Box d)) (w : Nat → Nat) :
    total L (fun x => w (pairs x)) = maskSum d (fun m => freq L m * w (pop m)) := by
  induction L with
  | nil => simp [freq]
  | cons x xs ih =>
    rw [total_cons, ih]
    simp only [freq, total_cons, Nat.add_mul, mask_add, mask_single]

theorem atom_insert (x : Box (d+1)) (i : Fin (d+1)) (b : Bool) (m : Word Bool d) :
    atom x (insert i b m) = matchBit (axis x i) b * atom (shrink x i) m := by
  induction d with
  | zero => rw [show i=0 by omega]; rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change matchBit x.1 m.1 * atom x.2 (insert j b m.2) =
        matchBit (axis x.2 j) b * (matchBit x.1 m.1 * atom (shrink x.2 j) m.2)
      rw [ih, Nat.mul_left_comm]

theorem together (L : List (Box (d+1))) (i : Fin (d+1)) (m : Word Bool d) :
    freq L (insert i false m) + 2*freq L (insert i true m) =
      sum3 (fun v => freq (restrictList L i v) m) := by
  simp only [freq, sum3, restrict_total, atom_insert, ← total_scale, ← total_plus]
  apply congrArg (total L)
  funext x
  rw [← Nat.add_mul, ← Nat.add_mul, side_mass]
  cases axis x i <;> simp [matchBit,isPair]

theorem cap (L : List (Box (d+1))) (i : Fin (d+1)) (m : Word Bool d) (v : Fin 3) :
    freq (restrictList L i v) m ≤ freq L (insert i false m) + freq L (insert i true m) := by
  simp only [freq, restrict_total, atom_insert, ← total_plus]
  apply total_le
  intro x _
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  cases axis x i <;> simp [matchBit, isPair, Side.hit] <;> split <;> decide

theorem project {L : List (Box (d+1))} (h : Double L) (i : Fin (d+1))
    (f : Word Bool d → Nat) (B : Nat)
    (cost : ∀ A : List (Box d), Double A → B ≤ maskSum d (fun m => freq A m * f m)) :
    3*B ≤ maskSum d (fun m =>
      (freq L (insert i false m)+2*freq L (insert i true m))*f m) := by
  have ht (v : Fin 3) := cost _ (restrict_double h i v)
  simp only [together, sum3, Nat.add_mul, mask_add]
  have := ht 0
  have := ht 1
  have := ht 2
  omega

theorem zero_eq (i : Fin (d+1)) : insert i false (zero d) = zero (d+1) := by
  induction d with
  | zero => rw [show i=0 by omega]; rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg (fun m => (false,m)) (ih j)

theorem even {L : List (Box d)} (h : Double L) : freq L (zero d) % 2 = 0 := by
  have atom_eq (x : Box d) : 2^pairs x % 2 = atom x (zero d) := by
    clear h L
    induction d with
    | zero => rfl
    | succ n ih =>
      cases e : x.1 <;> simp [atom,zero,matchBit,isPair,pairs,e,Nat.pow_succ,ih]
  have vol := volume h
  suffices aux : ∀ A : List (Box d), total A (fun x => 2^pairs x) % 2 = freq A (zero d) % 2 by
    rw [← aux L, vol]; omega
  intro A
  induction A with
  | nil => rfl
  | cons x A ih =>
    rw [total_cons,Nat.add_mod,atom_eq,ih]
    unfold freq
    rw [total_cons]
    omega

theorem no_one {L : List (Box (d+1))} (h : Double L) (i : Fin (d+1))
    (hz : freq L (zero (d+1)) = 0) : freq L (insert i true (zero d)) ≠ 1 := by
  have hs := together L i (zero d)
  have hu := cap L i (zero d)
  rw [zero_eq,hz,sum3] at hs
  have a (v : Fin 3) : freq (restrictList L i v) (zero d) ≤ freq L (insert i true (zero d)) := by
    simpa only [zero_eq,hz,Nat.zero_add] using hu v
  have h' (v : Fin 3) := And.intro (a v) (even (restrict_double h i v))
  have := h' 0
  have := h' 1
  have := h' 2
  omega

end Ternary.Joint
