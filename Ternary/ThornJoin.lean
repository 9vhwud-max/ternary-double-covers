import Ternary.ThornRails

/-! Test the six low labels of a cut on the special direction. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

/-- A 21-box row has the unique possible label g; 22-box rows use
the shelf v. The last row is fixed by the sum, even if it is large. -/
def rest (g : Nat) (v : List Nat) (u b n x y : Nat) : Bool :=
  let h := x+y
  within b h && within h u &&
    (decide (23 ≤ n) || if n = 21 then u-h == g else v.contains (u-h))

def nextRow (g : Nat) (v : List Nat) (u b n x : Nat) (can : Bool) :=
  decide (46 ≤ n) ||
    (can && rest g v u b (n-21) x g) ||
    (decide (44 ≤ n) && v.any fun y => rest g v u b (n-22) x y)

def acceptsRow (g : Nat) (shelf : List Nat) (v b n : Nat) : Bool :=
  decide (69 ≤ n) ||
    let u := v+b
    let can := within g v
    let a := shelf.filter fun x => within x v
    (can && nextRow g a u b (n-21) g true) ||
    (decide (66 ≤ n) && a.any fun x => nextRow g a u b (n-22) x false)

def jointPrice (f : Mat) :=
  9*(f.a.z+2*f.b.z+2*f.c.z+4*f.d.z) +
  10*(f.a.o+2*f.b.o+2*f.c.o+4*f.d.o) +
  6*(f.a.t+2*f.b.t+2*f.c.t+4*f.d.t)

def select (s : Slot) (p q r : Entry) :=
  let w := 41+p.1+q.1+r.1+(s.x.r-s.l)+p.2+q.2+r.2+s.x.z
  decide (s.base ≤ w) && decide (w ≤ s.top) &&
  (decide (67 ≤ w) || q.1 == 0) &&
  (decide (69 ≤ w) ||
    (decide (7 ≤ s.i+p.2) && decide (r.1+5 ≤ s.x.t-s.k+s.x.r-s.l) &&
     decide (r.2+5 ≤ s.l+s.x.z))) &&
  decide (144+r.2 ≤ 2*w+s.l+2*s.x.z) &&
  decide (432+2*w ≤ 2*(205+s.x.K-s.n)+r.2+6*s.x.z) &&
    let f := fuse s p q r
    decide (486 ≤ jointPrice f) &&
    acceptsRow jGoal jShelf f.jv.id (Band.mk f.b f.d).id w

/-- Build the aggregate table before splitting the last three directions. -/
def combine (s : Slot) (w : Rail) : List Mat :=
  let a := first s w
  if a.isEmpty then [] else
  let d := last s w
  if d.isEmpty then [] else
  let b := second s w
  a.flatMap fun p =>
    b.flatMap fun q =>
      d.filterMap fun r =>
        if select s p q r then some (fuse s p q r) else none

def joined (s : Slot) := (rails s).flatMap (combine s)

end Ternary.Thorn
