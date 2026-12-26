import Ternary.RazorbillLeading

/-! The disjoint assignment test and its symmetric quadratic part. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

/-- z,m are the local membership bits of the two sets;
    u,v the incoming parities from those sets. -/
def valid (z m u v : Bool) : Bool :=
  if z then !m && v else if m then !u else true

def digit (z m u v : Bool) : Option Bool :=
  if z || m then none else some (Bool.xor u v)

def factor (x : Option Bool) (z m u v : Bool) : Bool :=
  valid z m u v && decide (digit z m u v ≠ x)

def quad (x : Option Bool) (z m u v : Bool) : Bool :=
  match x with
  | none => z && m
  | some b => Bool.xor ((!b) && (z && m)) (Bool.xor (z && u) (m && v))

def rest (x : Option Bool) (z m u v : Bool) : Bool :=
  match x with
  | none => Bool.xor true (Bool.xor z m)
  | some b => Bool.xor b (Bool.xor (b && z) (Bool.xor ((!b) && m) (Bool.xor u v)))

theorem expand (x : Option Bool) (z m u v : Bool) :
    factor x z m u v = Bool.xor (quad x z m u v) (rest x z m u v) := by
  cases x with
  | none => revert z m u v; decide
  | some b => revert b z m u v; decide

theorem swap (x : Option Bool) (z m u v : Bool) :
    quad x z m u v = quad x m z v u := by
  cases x with
  | none => revert z m u v; decide
  | some b => revert b z m u v; decide

theorem coincident (x : Option Bool) (z u : Bool) :
    quad x z z u u = (z && decide (some true ≠ x)) := by
  cases x with
  | none => revert z u; decide
  | some b => revert b z u; decide

theorem quad_low (x : Option Bool) {Z M U V : Pairing α → Bool}
    (z : Low 1 Z) (m : Low 1 M) (u : Low 1 U) (v : Low 1 V) :
    Low 2 (fun w => quad x (Z w) (M w) (U w) (V w)) := by
  cases x with
  | none => exact z.mul m
  | some b =>
    exact .add ((const_low (n := 0) (!b)).mul (z.mul m))
      (.add (z.mul u) (m.mul v))

theorem rest_low (x : Option Bool) {Z M U V : Pairing α → Bool}
    (z : Low 1 Z) (m : Low 1 M) (u : Low 1 U) (v : Low 1 V) :
    Low 1 (fun w => rest x (Z w) (M w) (U w) (V w)) := by
  cases x with
  | none => exact .add (const_low true) (.add z m)
  | some b =>
    exact .add (const_low b) (.add ((const_low (n := 0) b).mul z)
      (.add ((const_low (n := 0) (!b)).mul m) (.add u v)))

def flow (D : Base α) (T : α → α → Bool) (x : Mask α) (i : α) :=
  parity D.axes fun j => T j i && x j

def row (D : Base α) (T : α → α → Bool) (x : Tile α) (i : α) (w : Pairing α) :=
  factor (x i) (w.1 i) (w.2 i) (flow D T w.1 i) (flow D T w.2 i)

def head (D : Base α) (T : α → α → Bool) (x : Tile α) (i : α) (w : Pairing α) :=
  quad (x i) (w.1 i) (w.2 i) (flow D T w.1 i) (flow D T w.2 i)

def lo (D : Base α) (T : α → α → Bool) (x : Tile α) (i : α) (w : Pairing α) :=
  rest (x i) (w.1 i) (w.2 i) (flow D T w.1 i) (flow D T w.2 i)

end Ternary.Razorbill
