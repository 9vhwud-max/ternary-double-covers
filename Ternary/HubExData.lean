import Ternary.FrontWitness
import Ternary.Lift

namespace Ternary.Active.Refine.Foot.Offset.HubEx
open Chart Lower Corner Cascade RG SupportCode OuterPay Cycle Front
attribute [local instance] Mixed.eachCut
variable {i j : Fin 5} {x : Window 5}

/-- Use the five-dimensional twisted cycle; each mask occurs twice. -/
def L : List (Box 5) := wide 5 ++ masks 5 ++ masks 5

theorem double : Double L := by
  intro x
  rw [L,count_join,count_join]
  have := certificate x; omega

theorem length : L.length = 56 := by decide +kernel

theorem cap : Five L := by
  intro i
  have q (j) : component L i j ≤ 1 := by unfold component; split <;> decide
  exact Nat.le_trans (sumI_mono q) (by decide)

/-- Lookup tables for the 1024 windows in base four, with star digit three.
All tables are checked by kernel reduction against the boxes. -/
def bitAt (n : Nat) (x : Window 5) := (n >>> Mixed.index x) &&& 1
def K := bitAt 0x36506600505000006600660000000000505000005050000036506600505036533ff5ff56f6f05055ff55ff5050506606f6f06606f6f000005050000050505055ff55ff5050505055ff55ff505050000050500000505000006600660000006606f6f06606f6f000006600660000006606f6f06606f6f

def N (x : Window 5) := 2 * bitAt 0x377077507670000077507750505000007670660076700000000000000000000077507750505000007750775050500000505000005050000000000000000000007670660076700000660066000000000076706600767 x

def F (i : Fin 5) := bitAt
    (if i = 0 then 0x3650660050500000660066000000000050500000505000000000000000000000365066005050000066006600000000005050000050500000000000000000000036506600505000006600660000000000505000005050000000000000000000003650660050500000660066000000000050500000505
     else if i = 1 then 0x3650660050500000365066005050000036506600505000003650660050500000505000005050000050500000505000005050000050500000505000005050000066006600000000006600660000000000660066000000000066006600000
     else if i = 2 then 0x3650365036503650505050505050505066006600660066000000000000000000505050505050505050505050505050500000000000000000000000000000000066006600660066000000000000000000660066006600660
     else if i = 3 then 0x3333555566660000555555550000000066660000666600000000000000000000555555550000000055555555000000000000000000000000000000000000000066660000666600000000000000000000666600006666
     else 0xff0ff00f0f00000ff00ff0000000000f0f00000f0f000000000000000000000ff00ff0000000000ff00ff000000000000000000000000000000000000000000f0f00000f0f000000000000000000000f0f00000f0f)

def T (x : Window 5) := sumI (fun i => F i x)
def center : Window 5 := (some 0,some 0,some 2,some 2,some 2,())
def root := put center 0 none

set_option maxHeartbeats 6000000

private theorem mass0 : ∀ b c d e : Cut,
    K (none,b,c,d,e,()) ≠ 0 →
    count L (none,b,c,d,e,()) = N (none,b,c,d,e,()) := by decide +kernel

private theorem mass1 : ∀ b c d e : Cut,
    K ((some 0),b,c,d,e,()) ≠ 0 →
    count L ((some 0),b,c,d,e,()) = N ((some 0),b,c,d,e,()) := by decide +kernel

private theorem mass2 : ∀ b c d e : Cut,
    K ((some 1),b,c,d,e,()) ≠ 0 →
    count L ((some 1),b,c,d,e,()) = N ((some 1),b,c,d,e,()) := by decide +kernel

private theorem mass3 : ∀ b c d e : Cut,
    K ((some 2),b,c,d,e,()) ≠ 0 →
    count L ((some 2),b,c,d,e,()) = N ((some 2),b,c,d,e,()) := by decide +kernel

theorem mass (x : Window 5) (h : K x ≠ 0) : count L x = N x := by
  rcases x with ⟨a,b,c,d,e,⟨⟩⟩
  rcases (show ∀ a : Cut, a = none ∨ a = some 0 ∨ a = some 1 ∨ a = some 2 by decide) a with q|q|q|q <;>
    subst a
  · exact mass0 b c d e h
  · exact mass1 b c d e h
  · exact mass2 b c d e h
  · exact mass3 b c d e h

private theorem flag0 : ∀ b c d e : Cut,
    field (wide 5) 0 (none,b,c,d,e,()) % 2 = F 0 (none,b,c,d,e,()) := by decide +kernel

private theorem flag1 : ∀ a c d e : Cut,
    field (wide 5) 1 (a,none,c,d,e,()) % 2 = F 1 (a,none,c,d,e,()) := by decide +kernel

private theorem flag2 : ∀ a b d e : Cut,
    field (wide 5) 2 (a,b,none,d,e,()) % 2 = F 2 (a,b,none,d,e,()) := by decide +kernel

private theorem flag3 : ∀ a b c e : Cut,
    field (wide 5) 3 (a,b,c,none,e,()) % 2 = F 3 (a,b,c,none,e,()) := by decide +kernel

private theorem flag4 : ∀ a b c d : Cut,
    field (wide 5) 4 (a,b,c,d,none,()) % 2 = F 4 (a,b,c,d,none,()) := by decide +kernel

private theorem independent (i : Fin 5) (x : Window 5) : F i (put x i none) = F i x := by
  rcases x with ⟨a,b,c,d,e,⟨⟩⟩
  revert a b c d e i; decide +kernel

theorem flag (i : Fin 5) (x : Window 5) : field (wide 5) i x % 2 = F i x := by
  rw [←field_self (wide 5) x i none,←independent i x]
  rcases x with ⟨a,b,c,d,e,⟨⟩⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with q|q|q|q|q <;> subst i
  · exact flag0 b c d e
  · exact flag1 a c d e
  · exact flag2 a b d e
  · exact flag3 a b c e
  · exact flag4 a b c d

end Ternary.Active.Refine.Foot.Offset.HubEx
