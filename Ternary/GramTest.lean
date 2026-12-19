import Ternary.Moments

/-!
# Eleven signed flag squares
The word `(x,y,a,c)` records the mark of the distinguished edge,
the mark in another direction, and the opposite marks (other, distinguished).
A feature vanishes unless x matches its indicated bit. All square weights
are nonnegative; splitting the entries into two signs keeps the inequality
over the naturals. The cube certificate uses no geometric realizability
assumptions beyond consistency of the twelve edge marks.
-/
namespace Ternary.Chart.Cube.Gram

structure Feature where
  bit : Nat
  row : List Int
  weight : Nat

def rows : List Feature :=
  [⟨0, [0,0,-1,2,1,-2,0,0], 4⟩,
   ⟨1, [0,0,-1,2,1,-2,0,0], 1⟩,
   ⟨1, [0,0,-1,-1,1,1,0,0], 1⟩,
   ⟨1, [0,0,-2,1,2,-1,0,0], 5⟩,
   ⟨0, [0,2,1,-2,1,-2,2,1], 2⟩,
   ⟨0, [0,2,1,1,1,1,2,-1], 6⟩,
   ⟨0, [0,2,2,1,2,1,2,-1], 8⟩,
   ⟨1, [0,2,0,-1,0,-1,2,0], 1⟩,
   ⟨1, [1,2,0,-1,0,-1,2,0], 1⟩,
   ⟨1, [1,2,0,0,0,0,-1,2], 7⟩,
   ⟨1, [1,2,0,1,0,1,-2,0], 12⟩]

def Feature.value (r : Feature) (x y a c : Nat) : Int :=
  if x = r.bit then r.row[4*y+2*a+c]?.getD 0 else 0

def directTerm (x y z a b c e : Nat) : List Feature → Nat
  | [] => 0
  | r :: rs =>
      let u := r.value x y a c
      let v := r.value x z b e
      r.weight*(u.toNat*v.toNat + (-u).toNat*(-v).toNat) + directTerm x y z a b c e rs

def crossTerm (x y z a b c e : Nat) : List Feature → Nat
  | [] => 0
  | r :: rs =>
      let u := r.value x y a c
      let v := r.value x z b e
      r.weight*(u.toNat*(-v).toNat + (-u).toNat*v.toNat) + crossTerm x y z a b c e rs

def outlay (x y z a b c d e f : Nat) :=
  246*(x*y+x*z+y*z) +
    (directTerm x y z a b c e rows + directTerm y x z c d a f rows + directTerm z x y e f b d rows)

def income (x y z a b c d e f : Nat) :=
  152*(x+y+z) + 152*(x*y*a*c + x*z*b*e + y*z*d*f) +
    (crossTerm x y z a b c e rows + crossTerm y x z c d a f rows + crossTerm z x y e f b d rows)

def check (i0 i2 i4 i6 j0 j1 j4 j5 k0 k1 k2 k3 : Nat) : Prop :=
    outlay i0 j0 k0 j1 k1 i2 k2 i4 j4 +
    outlay i0 j1 k1 j0 k0 i2 k3 i4 j5 +
    outlay i2 j0 k2 j1 k3 i0 k0 i6 j4 +
    outlay i2 j1 k3 j0 k2 i0 k1 i6 j5 +
    outlay i4 j4 k0 j5 k1 i6 k2 i0 j0 +
    outlay i4 j5 k1 j4 k0 i6 k3 i0 j1 +
    outlay i6 j4 k2 j5 k3 i4 k0 i2 j0 +
    outlay i6 j5 k3 j4 k2 i4 k1 i2 j1 ≤
    income i0 j0 k0 j1 k1 i2 k2 i4 j4 +
    income i0 j1 k1 j0 k0 i2 k3 i4 j5 +
    income i2 j0 k2 j1 k3 i0 k0 i6 j4 +
    income i2 j1 k3 j0 k2 i0 k1 i6 j5 +
    income i4 j4 k0 j5 k1 i6 k2 i0 j0 +
    income i4 j5 k1 j4 k0 i6 k3 i0 j1 +
    income i6 j4 k2 j5 k3 i4 k0 i2 j0 +
    income i6 j5 k3 j4 k2 i4 k1 i2 j1

instance (i0 i2 i4 i6 j0 j1 j4 j5 k0 k1 k2 k3 : Nat) :
    Decidable (check i0 i2 i4 i6 j0 j1 j4 j5 k0 k1 k2 k3) := by
  unfold check
  infer_instance

set_option maxHeartbeats 12000000 in
theorem vertices : ∀ i0 i2 i4 i6 j0 j1 j4 j5 k0 k1 k2 k3 : Fin 2,
    check i0.val i2.val i4.val i6.val j0.val j1.val j4.val j5.val k0.val k1.val k2.val k3.val := by
  decide +kernel

end Ternary.Chart.Cube.Gram
