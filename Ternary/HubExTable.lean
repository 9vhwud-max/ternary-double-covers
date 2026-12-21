import Ternary.HubExIsland

namespace Ternary.Active.Refine.Foot.Offset.HubEx
open Chart Lower Corner Cascade RG SupportCode OuterPay Cycle Front
attribute [local instance] Mixed.eachCut
variable {i j : Fin 5} {x : Window 5}

/-- Bits at the stars of weak and red lines. -/
def W (i : Fin 5) := bitAt
    (if i = 0 then 0x3650660050500000440044000000000040400000404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     else if i = 1 then 0x3650660050500000000000000000000000000000000000000000000000000000505000000000000000000000000000000000000000000000000000000000000066000000000000000000000000000000000000000000000000000000000
     else if i = 2 then 0x3650000000000000500000000000000060000000000000000000000000000000505000000000000050000000000000000000000000000000000000000000000066000000000000000000000000000000600000000000000
     else if i = 3 then 0x3000400040000000500040000000000060000000400000000000000000000000500040000000000050004000000000000000000000000000000000000000000060000000400000000000000000000000600000004000
     else 0x88088008080000088008800000000008080000080800000000000000000000080008000000000008000800000000000000000000000000000000000000000008000000080000000000000000000000080000000800)

def R (i : Fin 5) := bitAt
    (if i = 0 then 0x3650440040400000400040000000000040000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     else if i = 1 then 0x3650440040400000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000
     else if i = 2 then 0x3650000000000000400000000000000040000000000000000000000000000000500000000000000040000000000000000000000000000000000000000000000060000000000000000000000000000000400000000000000
     else if i = 3 then 0x3000400040000000400040000000000040000000400000000000000000000000500000000000000040000000000000000000000000000000000000000000000060000000000000000000000000000000400000000000
     else 0x88088008080000080008000000000008000000080000000000000000000000080000000000000008000000000000000000000000000000000000000000000008000000000000000000000000000000080000000000)

def weakBit (i : Fin 5) (x : Window 5) := W i (put x i none)
def redBit (i : Fin 5) (x : Window 5) := R i (put x i none)
def nearBit (x : Window 5) := if sumI (fun i => weakBit i x) = 0 then 0 else 1
def redCount (x : Window 5) := sumI (fun i => redBit i x)
def excessBit (x : Window 5) :=
  if N x = 2 then
    if T x = 4 then 3*(redCount x + redCount x - 4)
    else if T x = 5 then 2*(redCount x + 3*redCount x - 8) else 0
  else 0

def heavyBit := bitAt 0x220022000000000010100000101000000000000000000000000100020000005000010000000006000000000200000000000000005050000008010800000000500801080000000000000000000000000000006600000000000080000200800000000000000000060000800002008
def which (x : Window 5) : Fin 5 :=
  if x.1 = none then 0 else if x.2.1 = none then 1 else if x.2.2.1 = none then 2
  else if x.2.2.2.1 = none then 3 else 4

def quoted (x : Window 5) := if N x = 0 then 0 else tariff (T x)
def value (x : Window 5) := if N x = 0 then 0 else base (T x)

def CheckLine (i : Fin 5) (x : Window 5) :=
  (F i x = 1 →
    T x = 1 ∧ allAt i N x = 6 ∧
    (allAt i value x < 258 ↔ W i x = 1) ∧
    (allAt i quoted x < 36 ↔ R i x = 1) ∧
    (R i x = 1 → W i x = 1 ∧ allAt i T x = 12)) ∧
  (F i x ≠ 1 → W i x = 0 ∧ R i x = 0) ∧ W i x ≤ 1 ∧ R i x ≤ 1

set_option synthInstance.maxSize 3000
set_option maxHeartbeats 4000000

private theorem line0 : ∀ b c d e : Cut,
    CheckLine 0 (none,b,c,d,e,()) := by unfold CheckLine; decide +kernel

private theorem line1 : ∀ a c d e : Cut,
    CheckLine 1 (a,none,c,d,e,()) := by unfold CheckLine; decide +kernel

private theorem line2 : ∀ a b d e : Cut,
    CheckLine 2 (a,b,none,d,e,()) := by unfold CheckLine; decide +kernel

private theorem line3 : ∀ a b c e : Cut,
    CheckLine 3 (a,b,c,none,e,()) := by unfold CheckLine; decide +kernel

private theorem line4 : ∀ a b c d : Cut,
    CheckLine 4 (a,b,c,d,none,()) := by unfold CheckLine; decide +kernel

theorem lines (i : Fin 5) (x : Window 5) : CheckLine i (put x i none) := by
  rcases x with ⟨a,b,c,d,e,⟨⟩⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with q|q|q|q|q <;> subst i
  · exact line0 b c d e
  · exact line1 a c d e
  · exact line2 a b d e
  · exact line3 a b c e
  · exact line4 a b c d

theorem highTest (x : Window 5) : heavyBit x ≠ 0 →
    N x = 0 ∧ F (which x) x = 1 ∧ 48 ≤ allAt (which x) quoted x ∧ heavyBit x = 1 := by
  rcases x with ⟨a,b,c,d,e,⟨⟩⟩
  revert a b c d e; decide +kernel

theorem redStar : ∀ i, redBit i center = 1 := by decide +kernel

theorem highTotal : subtotal K heavyBit = 40 := by decide +kernel

theorem nearTotal : subtotal K nearBit = 250 := by decide +kernel

theorem rawTotal : subtotal K excessBit = 360 := by decide +kernel

end Ternary.Active.Refine.Foot.Offset.HubEx
