import Ternary.SupportDefs

namespace Ternary.Support

def size3 (x : P3) := c30 x + c31 x + c32 x + c33 x

def rigidP (x : P3) : Prop :=
  (size3 x = 11 →
    x=(((0,3),(0,0)),((0,0),(4,4))) ∨
    x=(((0,0),(3,0)),((0,4),(0,4))) ∨
    x=(((0,0),(0,4)),((3,0),(0,4)))) ∧
  (size3 x = 12 → x.1.1.2 ≤ 3 ∧ x.1.2.1 ≤ 3 ∧ x.2.1.1 ≤ 3)

end Ternary.Support
