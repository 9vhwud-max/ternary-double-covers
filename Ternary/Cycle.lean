import Ternary.Basic

/-! A two-state walk with a twist at the boundary. Single-flip paths
    can be doubled by widening just their flip coordinate. -/
namespace Ternary
namespace Cycle

variable {d : Nat}

def front (s : Side) (L : List (Box d)) : List (Box (d+1)) :=
  L.map fun b => (s,b)

@[simp] theorem len_front (s : Side) (L : List (Box d)) :
    (front s L).length = L.length := by unfold front; exact List.length_map _

@[simp] theorem count_join (A B : List (Box d)) (x : Point d) :
    tally (A ++ B) x = tally A x + tally B x := by
  simp [tally]

@[simp] theorem count_front (s : Side) (L : List (Box d)) (x : Point (d+1)) :
    tally (front s L) x = s.hit x.1 * tally L x.2 := by
  induction L with
  | nil => change 0 = _ * 0; rw [Nat.mul_zero]
  | cons b bs ih =>
    change s.hit x.1 * hit b x.2 + tally (front s bs) x =
      s.hit x.1 * (hit b x.2 + tally bs x.2)
    rw [ih, Nat.mul_add]

def digit (b : Bool) : Fin 3 := if b then 1 else 0
def stay (b : Bool) := Side.omitOne (digit (!b))
def turn (b : Bool) := Side.one (digit b)

def solid (s : Side) : (n : Nat) → List (Box n)
  | 0 => [()]
  | n+1 => front s (solid s n)

@[simp] theorem len_solid (s : Side) (n : Nat) : (solid s n).length = 1 := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [solid, len_front, ih]

/-- One state change. With wide = true the flip accepts either active letter. -/
def single (wide : Bool) (b : Bool) : (n : Nat) → List (Box n)
  | 0 => []
  | n+1 => front (stay b) (single wide b n) ++
      front (if wide then Side.omitOne 2 else turn b) (solid (stay (!b)) n)

@[simp] theorem len_single (w b : Bool) (n : Nat) : (single w b n).length = n := by
  induction n <;> simp_all [single]

/-- Nonzero even-turn paths and odd paths with at least three turns.
    We store both parities so the recurrence is structural. -/
def extra : (n : Nat) → Bool → List (Box n) × List (Box n)
  | 0, _ => ([], [])
  | n+1, b =>
    (front (stay b) (extra n b).1 ++
       front (turn b) (single false (!b) n ++ (extra n (!b)).2),
     front (stay b) (extra n b).2 ++ front (turn b) (extra n (!b)).1)

def even (n : Nat) (b : Bool) := solid (stay b) n ++ (extra n b).1
def odd (n : Nat) (b : Bool) := single false b n ++ (extra n b).2
def wide (n : Nat) := single true false n ++ single true true n
def masks (n : Nat) :=
  (extra n false).2 ++ (extra n true).2 ++ solid (.one 2) n

private theorem lengths (n : Nat) (b : Bool) :
    (even n b).length + (odd n b).length = 2^n ∧
    (even n b).length = (even n (!b)).length ∧
    (odd n b).length = (odd n (!b)).length := by
  induction n generalizing b with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h := ih b
    simp only [even, odd, List.length_append, len_single, len_solid] at h ⊢
    simp only [extra, List.length_append, len_front, len_single, Bool.not_not, Nat.pow_succ]
    omega

theorem len_wide (n : Nat) : (wide n).length = 2*n := by
  simp [wide]; omega

theorem len_masks (n : Nat) (hn : 0 < n) :
    (masks n).length + 2*n = 2^n + 1 := by
  cases n with
  | zero => contradiction
  | succ n =>
    have h := lengths n false
    simp only [even, odd, List.length_append, len_single, len_solid, Bool.not_false] at h
    simp only [masks, extra, List.length_append, len_front, len_solid, Bool.not_false,
      Bool.not_true, Nat.pow_succ]
    omega

theorem even_step (b : Bool) (x : Point (d+1)) :
    tally (even (d+1) b) x = (stay b).hit x.1 * tally (even d b) x.2 +
      (turn b).hit x.1 * tally (odd d (!b)) x.2 := by
  simp only [even, odd, solid, extra, count_join, count_front, Nat.mul_add]
  omega

theorem odd_step (b : Bool) (x : Point (d+1)) :
    tally (odd (d+1) b) x = (stay b).hit x.1 * tally (odd d b) x.2 +
      (turn b).hit x.1 * tally (even d (!b)) x.2 := by
  simp only [even, odd, single, extra, count_join, count_front, Nat.mul_add, Bool.false_eq_true,
    ite_false]
  omega

private theorem trit : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

/-- With the end state fixed there is a unique path: run the rule backwards. -/
theorem terminal (b : Bool) (x : Point d) :
    tally (even d b) x + tally (odd d (!b)) x = 1 := by
  induction d generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [even_step, odd_step, Bool.not_not]
    have h := ih b x.2
    rcases trit x.1 with e|e|e <;> cases b <;>
      simp [e, stay, turn, digit, Side.hit] at h ⊢ <;> omega

/-- Twisted closure admits exactly one path, except on the all-2 word. -/
theorem twisted (x : Point d) :
    tally (odd d false) x + tally (odd d true) x + tally (solid (.one 2) d) x = 1 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [odd_step, odd_step, solid, count_front]
    have h := ih x.2
    have h₀ := terminal false x.2
    have h₁ := terminal true x.2
    rcases trit x.1 with e|e|e <;>
      simp [e, stay, turn, digit, Side.hit] at h₀ h₁ ⊢ <;> omega

/-- Telescoping at one end. Widening differs from doubling by a boundary term. -/
theorem telescope (b : Bool) (x : Point d) :
    tally (single true b d) x + tally (solid (stay b) d) x =
    2 * tally (single false b d) x + tally (solid (stay (!b)) d) x := by
  induction d with
  | zero => simp [solid, single, tally, hit]
  | succ n ih =>
    have h := ih x.2
    simp only [single, solid, count_join, count_front]
    rcases trit x.1 with e|e|e <;> cases b <;>
      simp [e, stay, turn, digit, Side.hit] at h ⊢ <;> omega

/-- The cycle certificate, including the zero-dimensional boundary case. -/
theorem certificate (x : Point d) : tally (wide d) x + 2 * tally (masks d) x = 2 := by
  have ht := twisted x
  have hf := telescope false x
  have hg := telescope true x
  simp only [Bool.not_false, Bool.not_true, odd, wide, masks, count_join] at ht hf hg ⊢
  omega

end Cycle
end Ternary
