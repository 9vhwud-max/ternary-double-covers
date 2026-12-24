import Ternary.ThornBands

/-! Enumerate each of the three undetermined rank splits separately. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

def alternatives (x : Grade) : List Band :=
  if x = ⟨0,9,0,6,6⟩ then [
    ⟨⟨0,9,0,0⟩,⟨0,0,6,6⟩⟩,
    ⟨⟨0,0,0,6⟩,⟨9,0,0,6⟩⟩] else
  if x = ⟨0,3,7,8,4⟩ then [
    ⟨⟨0,0,4,4⟩,⟨3,3,4,4⟩⟩,
    ⟨⟨0,3,3,2⟩,⟨0,4,6,4⟩⟩,
    ⟨⟨0,3,4,0⟩,⟨0,3,8,4⟩⟩,
    ⟨⟨0,0,4,0⟩,⟨3,3,8,4⟩⟩,
    ⟨⟨0,3,3,4⟩,⟨0,4,4,4⟩⟩,
    ⟨⟨0,3,3,0⟩,⟨0,4,8,4⟩⟩,
    ⟨⟨0,3,4,4⟩,⟨0,3,4,4⟩⟩,
    ⟨⟨0,0,7,1⟩,⟨3,0,7,4⟩⟩,
    ⟨⟨0,3,0,5⟩,⟨0,7,3,4⟩⟩,
    ⟨⟨0,0,7,0⟩,⟨3,0,8,4⟩⟩,
    ⟨⟨0,3,3,3⟩,⟨0,4,5,4⟩⟩,
    ⟨⟨0,3,0,4⟩,⟨0,7,4,4⟩⟩,
    ⟨⟨0,3,4,3⟩,⟨0,3,5,4⟩⟩] else
  if x = ⟨0,3,9,5,5⟩ then [
    ⟨⟨0,0,0,5⟩,⟨3,9,0,5⟩⟩,
    ⟨⟨0,3,6,0⟩,⟨0,3,5,5⟩⟩,
    ⟨⟨0,0,6,0⟩,⟨3,3,5,5⟩⟩,
    ⟨⟨0,3,0,5⟩,⟨0,9,0,5⟩⟩,
    ⟨⟨0,0,7,0⟩,⟨3,2,5,5⟩⟩,
    ⟨⟨0,3,5,0⟩,⟨0,4,5,5⟩⟩,
    ⟨⟨0,3,2,3⟩,⟨0,7,2,5⟩⟩,
    ⟨⟨0,3,3,0⟩,⟨0,6,5,5⟩⟩,
    ⟨⟨0,3,6,2⟩,⟨0,3,3,5⟩⟩,
    ⟨⟨0,3,5,2⟩,⟨0,4,3,5⟩⟩,
    ⟨⟨0,3,4,0⟩,⟨0,5,5,5⟩⟩] else
  if x = ⟨0,5,4,9,4⟩ then [
    ⟨⟨0,2,4,0⟩,⟨3,0,9,4⟩⟩,
    ⟨⟨0,3,4,0⟩,⟨2,0,9,4⟩⟩,
    ⟨⟨0,5,0,5⟩,⟨0,4,4,4⟩⟩,
    ⟨⟨0,5,0,4⟩,⟨0,4,5,4⟩⟩] else
  if x = ⟨0,5,6,6,5⟩ then [
    ⟨⟨0,2,4,0⟩,⟨3,2,6,5⟩⟩,
    ⟨⟨0,3,4,0⟩,⟨2,2,6,5⟩⟩,
    ⟨⟨0,5,2,3⟩,⟨0,4,3,5⟩⟩] else
  if x = ⟨0,7,3,7,5⟩ then [
    ⟨⟨0,0,0,6⟩,⟨7,3,1,5⟩⟩,
    ⟨⟨0,7,2,1⟩,⟨0,1,6,5⟩⟩,
    ⟨⟨0,7,2,0⟩,⟨0,1,7,5⟩⟩] else
  if x = ⟨0,9,0,8,5⟩ then [
    ⟨⟨0,0,0,8⟩,⟨9,0,0,5⟩⟩,
    ⟨⟨0,9,0,0⟩,⟨0,0,8,5⟩⟩,
    ⟨⟨0,0,0,6⟩,⟨9,0,2,5⟩⟩,
    ⟨⟨0,9,0,2⟩,⟨0,0,6,5⟩⟩] else
  if x = ⟨0,9,2,5,6⟩ then [
    ⟨⟨0,0,2,5⟩,⟨9,0,0,6⟩⟩,
    ⟨⟨0,9,0,0⟩,⟨0,2,5,6⟩⟩,
    ⟨⟨0,9,2,0⟩,⟨0,0,5,6⟩⟩] else
  if x = ⟨2,0,8,8,4⟩ then [
    ⟨⟨2,0,4,0⟩,⟨0,4,8,4⟩⟩,
    ⟨⟨2,0,4,4⟩,⟨0,4,4,4⟩⟩,
    ⟨⟨2,0,4,2⟩,⟨0,4,6,4⟩⟩] else
  if x = ⟨2,0,10,5,5⟩ then [
    ⟨⟨2,0,0,5⟩,⟨0,10,0,5⟩⟩,
    ⟨⟨2,0,6,0⟩,⟨0,4,5,5⟩⟩,
    ⟨⟨2,0,7,0⟩,⟨0,3,5,5⟩⟩] else
  if x = ⟨2,8,0,6,6⟩ then [
    ⟨⟨2,0,0,6⟩,⟨8,0,0,6⟩⟩,
    ⟨⟨2,8,0,0⟩,⟨0,0,6,6⟩⟩] else []

theorem alternatives_in {y : Band} (h : y ∈ thin) : y ∈ alternatives y.grade := by
  have e : thin.all (fun b => (alternatives b.grade).contains b) = true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp e y h)

def Col.join (x y : Col) := Col.mk (max x.z y.z) (max x.o y.o) (max x.t y.t) (max x.h y.h)

def Band.join (x y : Band) := Band.mk (x.l.join y.l) (x.r.join y.r)

/-- In modes 0, 1, 2 we know one, two, three of the rows, respectively. -/
structure Rail where
  mode : Nat
  u : Band
  v : Band
deriving Repr

def free : Rail := ⟨0,seed,seed⟩
def openEnd (y : Band) : Rail := ⟨1,seed.plus y,seed.join y⟩
def closedEnd (y z : Band) : Rail := ⟨2,(seed.plus y).plus z,(seed.join y).join z⟩

def rails (s : Slot) : List Rail :=
  if 67 ≤ s.n then [free] else
    (cheap.filter (possible s)).flatMap fun g =>
      let d := s.left.diff g
      if 23 ≤ d.total then (alternatives g).map openEnd
      else (alternatives g).flatMap fun y => (alternatives d).map (closedEnd y)

abbrev Entry := Nat × Nat

/-- a,b are the available counts without/with i at the corresponding
projected rank. Among these, e,p have j. The other entries are a-e,b-p.
Use u for the sum of known rows, and v for their componentwise maximum. -/
def splitAt (w a b ul ur vl vr : Nat) : List Entry :=
  if w = 2 then
    let lo := max (b-ul) (max ((ur+1-a)/2) (ur+vl-a-b))
    let hi := min b (min (ur/2) (ur-vr))
    if ur < vr then [] else (segment lo hi).map fun p => (ur-2*p,p)
  else
    let lo := if w = 0 then 0 else b-ul
    let hi := if w = 0 then b else min b ur
    (segment lo hi).flatMap fun p =>
      if a+b-p < vl || a+2*(b-p) < ul then [] else
      let n := max (vr-p) (ur-2*p)
      let m := min a (min (a+b-p-vl) (a+2*(b-p)-ul))
      (segment n m).map fun e => (e,p)

def first (s : Slot) (w : Rail) : List Entry :=
  (splitAt w.mode (s.x.b-s.i) s.j w.u.l.o w.u.r.z w.v.l.o w.v.r.z).filter fun p =>
    decide (69 ≤ s.top) || decide (7 ≤ s.i+p.2)

def second (s : Slot) (w : Rail) : List Entry :=
  (splitAt w.mode (s.x.c-s.j) s.k w.u.l.t w.u.r.o w.v.l.t w.v.r.o).filter fun q =>
    decide (67 ≤ s.top) || q.1 == 0

def last (s : Slot) (w : Rail) : List Entry :=
  (splitAt w.mode (s.x.t-s.k) s.l w.u.l.h w.u.r.t w.v.l.h w.v.r.t).filter fun r =>
    (decide (69 ≤ s.top) ||
      (decide (r.1+5 ≤ s.x.t-s.k+s.x.r-s.l) && decide (r.2+5 ≤ s.l+s.x.z))) &&
    decide (432+2*s.base ≤ 2*(205+s.x.K-s.n)+r.2+6*s.x.z) &&
    decide (144+r.2 ≤ 2*s.top+s.l+2*s.x.z)

def fuse (s : Slot) (p q r : Entry) : Mat :=
  ⟨⟨s.x.a,s.x.b-s.i-p.1,s.x.c-s.j-q.1,s.x.t-s.k-r.1⟩,
   ⟨p.1,q.1,r.1,s.x.r-s.l⟩,⟨s.i,s.j-p.2,s.k-q.2,s.l-r.2⟩,⟨p.2,q.2,r.2,s.x.z⟩⟩

end Ternary.Thorn
