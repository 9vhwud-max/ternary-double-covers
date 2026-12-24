import Ternary.ThornBase

/-! Graded restrictions at a pivot with a prescribed minimum section. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


structure Grade where
  a : Nat
  b : Nat
  c : Nat
  t : Nat
  r : Nat
deriving DecidableEq, Repr

def optimum : Grade := ⟨0,9,0,6,6⟩

def cheap : List Grade := [
  ⟨0,9,0,6,6⟩,
  ⟨0,3,7,8,4⟩,
  ⟨0,3,9,5,5⟩,
  ⟨0,5,4,9,4⟩,
  ⟨0,5,6,6,5⟩,
  ⟨0,7,3,7,5⟩,
  ⟨0,9,0,8,5⟩,
  ⟨0,9,2,5,6⟩,
  ⟨2,0,8,8,4⟩,
  ⟨2,0,10,5,5⟩,
  ⟨2,8,0,6,6⟩]

def Grade.total (x : Grade) := x.a+x.b+x.c+x.t+x.r
def Grade.tax (x : Grade) := 7*x.a+6*x.b+4*x.c
def Grade.ok (x : Grade) :=
  if x.total ≤ 22 then cheap.contains x else decide (46 ≤ x.tax) && decide (6 ≤ 3*x.a+2*x.b)

def Grade.under (x y : Grade) :=
  decide (x.a ≤ y.a) && decide (x.b ≤ y.b) && decide (x.c ≤ y.c) &&
  decide (x.t ≤ y.t) && decide (x.r ≤ y.r)

def Grade.plus (x y : Grade) : Grade :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.t+y.t,x.r+y.r⟩

def Grade.diff (x y : Grade) : Grade :=
  ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.t-y.t,x.r-y.r⟩

/-- The four interior rank counts of boxes with a pair on the chosen axis.
The omitted two degrees are zero and x.z. -/
structure Slot where
  x : Counts
  i : Nat
  j : Nat
  k : Nat
  l : Nat
deriving DecidableEq, Repr

def Slot.n (s : Slot) := 41+s.i+s.j+s.k+s.l+s.x.z
def Slot.pay (s : Slot) : Grade := ⟨s.i,s.j,s.k,s.l,s.x.z⟩
def Slot.v (s : Slot) : Grade :=
  ⟨s.x.a+s.i,s.x.b-s.i+s.j,s.x.c-s.j+s.k,s.x.t-s.k+s.l,s.x.r-s.l+s.x.z⟩
def Slot.u (s : Slot) : Grade := s.v.plus s.pay
def Slot.left (s : Slot) := s.u.diff optimum
def Slot.base (s : Slot) := min s.n 66
def Slot.top (s : Slot) := 205+s.x.K-s.n-3*s.base

/-- Test the middle grade of a size-ordered triple. The largest one is forced. -/
def possible (s : Slot) (y : Grade) : Bool :=
  decide (21+2*y.total ≤ s.n) && decide (s.i ≤ y.a) && decide (s.k ≤ y.c) &&
  y.under s.left && y.under s.v &&
  let z := s.left.diff y
  z.under s.v && z.ok

def accepts (s : Slot) :=
  decide (s.l ≤ s.x.r) && decide (6 ≤ s.x.r-s.l+s.x.z) &&
  decide (6 ≤ s.x.t-s.k+s.l) &&
  decide (144 ≤ 2*s.n+s.u.r) && decide (146 ≤ s.u.tax) &&
  (decide (67 ≤ s.n) ||
    (decide (s.i ≤ 2) &&
      (if s.n ≤ 64 || (s.n == 65 && 4 < s.u.a) then possible s optimum
       else cheap.any (possible s))))

def startRank (n : Nat) := n + 4*min n 66 - 205

def scanRanks (x : Counts) (n : Nat) : List Slot :=
  let hi := if n ≤ 64 then 0 else if n < 67 then min 2 x.b else x.b
  (segment 0 hi).flatMap fun i =>
    (segment (9+i-x.b) x.c).flatMap fun j =>
      let top := n-41-x.z-i-j
      (segment (top-x.r) (if n ≤ 64 then 0 else min top x.t)).filterMap fun k =>
        let s : Slot := ⟨x,i,j,k,top-k⟩
        if s.n == n && accepts s then some s else none

def openings (n : Nat) := (profiles (startRank n)).flatMap fun x => scanRanks x n


end Ternary.Thorn
