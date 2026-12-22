import Ternary.DawnMix

/-! Single-axis incidence for mixed covers. We count a mask once in
the price and twice in the point multiplicity. -/
namespace Ternary.EmberAxis
open DawnMix
set_option maxHeartbeats 1000000
variable {d : Nat}

structure Bag (d : Nat) where
  s : List (Box d)
  m : List (Box d)

def price (L : Bag d) := L.s.length + L.m.length
def mass (L : Bag d) (x : Point d) := tally L.s x + 2*tally L.m x
def exactTwo (L : Bag d) := ∀ x, mass L x = 2

theorem floorPrice {L : Bag d} (lo : Floor d) (h : exactTwo L) :
    2^d ≤ price L := lo L.s L.m h

def select (f : Side → Nat) (A : List (Box (d+1))) : List (Box d) :=
  A.flatMap fun b => List.replicate (f b.1) b.2

def scan (L : Bag (d+1)) (f : Side → Nat) : Bag d :=
  ⟨select f L.s,select f L.m⟩

def pair : Side → Nat
  | .omitOne _ => 1
  | _ => 0

def single : Side → Nat
  | .one _ => 1
  | _ => 0

def strip (L : Bag (d+1)) (i : Fin 3) := scan L (fun a => a.hit i)
def P (L : Bag (d+1)) := scan L pair
def R (L : Bag (d+1)) := scan L single
def q (L : Bag (d+1)) := mass (P L)

private theorem cons (f : Side → Nat) (b : Box (d+1)) (A : List (Box (d+1))) :
    select f (b::A) = List.replicate (f b.1) b.2 ++ select f A := by simp [select]

private theorem sizes (A : List (Box (d+1))) :
    (select (·.hit 0) A).length + (select (·.hit 1) A).length +
      (select (·.hit 2) A).length + (select single A).length = 2*A.length := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    have e : ∀ s : Side, s.hit 0 + s.hit 1 + s.hit 2 + single s = 2 := by
      intro s;cases s with
      | one i | omitOne i => revert i;decide
    have := e b.1
    simp only [cons,List.length_append,List.length_replicate,List.length_cons]
    omega

private theorem traces (A : List (Box (d+1))) (x : Point d) :
    tally (select single A) x + 2*tally (select pair A) x =
      tally A (0,x) + tally A (1,x) + tally A (2,x) := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    have m (f) : tally (select f (b::A)) x =
        f b.1 * hit b.2 x + tally (select f A) x := by
      rw [cons,Cycle.count_join]
      simp [tally]
    have y (i : Fin 3) : tally (b::A) (i,x) =
        b.1.hit i * hit b.2 x + tally A (i,x) := by rfl
    have e : ∀ s : Side, s.hit 0 + s.hit 1 + s.hit 2 = single s + 2*pair s := by
      intro s;cases s with
      | one i | omitOne i => revert i;decide
    have := congrArg (· * hit b.2 x) (e b.1)
    rw [m,m,y,y,y];grind

private theorem slice (A : List (Box (d+1))) (i : Fin 3) (x : Point d) :
    tally (select (·.hit i) A) x = tally A (i,x) := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    rw [cons,Cycle.count_join,ih]
    change tally _ _ + _ = b.1.hit i * hit b.2 x + _
    simp [tally];rfl

variable {L : Bag (d+1)}

theorem sliceExact (h : exactTwo L) (i : Fin 3) : exactTwo (strip L i) := by
  intro x
  change tally (select (·.hit i) L.s) x + 2*tally (select (·.hit i) L.m) x = _
  rw [slice,slice]
  exact h (i,x)

theorem activity (h : exactTwo L) (x : Point d) :
    mass (R L) x + 2*q L x = 6 := by
  have f (i : Fin 3) : tally L.s (i,x) + 2*tally L.m (i,x) = 2 := h (i,x)
  have := traces L.s x;have := traces L.m x
  have := f 0;have := f 1;have := f 2
  simp only [R,q,P,mass,scan]
  omega

def slack (L : Bag (d+1)) (i : Fin 3) := price (strip L i) - 2^d
def extra (L : Bag (d+1)) := slack L 0 + slack L 1 + slack L 2

theorem identity (lo : Floor d) (h : exactTwo L) :
    price (R L) + extra L + 3*2^d = 2*price L := by
  have w (i : Fin 3) : slack L i + 2^d = price (strip L i) :=
    Nat.sub_add_cancel (floorPrice lo (sliceExact h i))
  have := w 0;have := w 1;have := w 2
  have := sizes L.s;have := sizes L.m
  simp only [price,strip,R,scan,extra] at *
  omega

end Ternary.EmberAxis
