import Ternary.FootSearch

/-! A concrete five-axis obstruction to the local triangle screen.
The first four coordinates omit a single ternary letter on every box;
only the fifth coordinate uses both types of sides. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Chart Lower SupportCode

def B : List (Box 5) :=
  [(.omitOne 0, .omitOne 0, .omitOne 0, .omitOne 0, .one 0, ()),
   (.omitOne 0, .omitOne 0, .omitOne 2, .omitOne 2, .one 1, ()),
   (.omitOne 0, .omitOne 1, .omitOne 0, .omitOne 0, .omitOne 0, ()),
   (.omitOne 0, .omitOne 1, .omitOne 2, .omitOne 2, .omitOne 1, ()),
   (.omitOne 0, .omitOne 2, .omitOne 1, .omitOne 1, .omitOne 2, ()),
   (.omitOne 1, .omitOne 0, .omitOne 1, .omitOne 0, .one 1, ()),
   (.omitOne 1, .omitOne 0, .omitOne 2, .omitOne 1, .one 0, ()),
   (.omitOne 1, .omitOne 1, .omitOne 1, .omitOne 0, .omitOne 1, ()),
   (.omitOne 1, .omitOne 1, .omitOne 2, .omitOne 1, .omitOne 0, ()),
   (.omitOne 1, .omitOne 2, .omitOne 0, .omitOne 2, .omitOne 2, ()),
   (.omitOne 2, .omitOne 0, .omitOne 0, .omitOne 1, .one 1, ()),
   (.omitOne 2, .omitOne 0, .omitOne 1, .omitOne 2, .one 0, ()),
   (.omitOne 2, .omitOne 1, .omitOne 0, .omitOne 1, .omitOne 1, ()),
   (.omitOne 2, .omitOne 1, .omitOne 1, .omitOne 2, .omitOne 0, ()),
   (.omitOne 2, .omitOne 2, .omitOne 2, .omitOne 0, .omitOne 2, ())]

/-- Ternary letters come first; the fourth cut is encoded by 3. -/
def digit : Cut → Nat
  | none => 3
  | some v => v.val

def index (x : Window 5) : Nat :=
  256*digit x.1 + 64*digit x.2.1 + 16*digit x.2.2.1 +
    4*digit x.2.2.2.1 + digit x.2.2.2.2.1

def bit (n : Nat) (x : Window 5) : Bool :=
  ((n >>> index x) &&& 1) == 1

/-- Support, all selected positions, and the unit-deficit submask. -/
def P : Window 5 → Bool :=
  bit 0xff00fff0fff00000bb309bb0bab0000077306770757000000000000000000000fff0fff00ff00000b9b0bba03bb0000076707750377000000000000000000000fff0f0f0fff00000abb0b3b0bb90000057707370776
def U : Window 5 → Bool :=
  bit 0xff00f0f00ff00000a93093a03a9000005630635035600000330003303030ff00ff0ffffffff09a33ff399ffafaf06533ff366ff5f5f000003030330003300ffffffffff00ff039a9f9faffa33ff03656f6f5ff533ff00000033030303300f0fffff0f0fffff0a39aaff3f3f9ff9053655ff3f3f6ff6
def E : Window 5 → Bool :=
  bit 0xff00f0f00ff00000a93093a03a9000005630635035600000330003303030ff00ff0ffffffff09a33ff399ffafaf06533ff366ff5f5f000003030330003300ffffffffff00ff039a9f9faffa33ff03656f6f5ff533ff00000033030303300f0fffff0f0fffff0a39aafb3b3b9bb90536557737376776

def fast (x : Window 5) : Nat := 2 * mask P x

@[instance_reducible] def eachCut (p : Cut → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p none ∧ p (some 0) ∧ p (some 1) ∧ p (some 2)) (by
    constructor
    · rintro ⟨a,b,c,d⟩ (_|v)
      · exact a
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> assumption
    · exact fun h => ⟨h _,h _,h _,h _⟩)

theorem every (Q : Window 5 → Prop) (h : ∀ a b c d e : Cut, Q (a,b,c,d,e,())) (x : Window 5) : Q x := by
  rcases x with ⟨a,b,c,d,e,⟨⟩⟩
  exact h _ _ _ _ _

theorem length : B.length = 15 := by rfl

end Ternary.Active.Refine.Foot.Mixed
