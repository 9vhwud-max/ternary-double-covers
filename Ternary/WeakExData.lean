import Ternary.Fuse
import Ternary.Lift

namespace Ternary.Active.Refine.Foot.Offset.WeakEx
open Chart Lower Cascade SupportCode OuterPay Cycle
attribute [local instance] Mixed.eachCut
variable {d : Nat} {L : List (Box d)} {i j : Fin 4} {x : Window 4}

def id4 (x : Window 4) := 64*Mixed.digit x.1 + 16*Mixed.digit x.2.1 +
  4*Mixed.digit x.2.2.1 + Mixed.digit x.2.2.2.1

def test (n : Nat) (x : Window 4) := (n >>> id4 x) &&& 1
def pop (x : Window 4) := 2 * test 0x3770775076700000775077505050000076706600767 x
def copies (x : Window 4) := test 0xb7ff7c9af99ffafa7c9acc00a00a9090fafaa00aa00afafaf99f9090f99f9090 x +
  3 * test 0x4800800000000000800000000000000000000000000000000000000000000000 x
def flag (i : Fin 4) (x : Window 4) :=
  test (if i=0 then 0x36506600505000003650660050500000365066005050000036506600505
    else if i=1 then 0x36503650365036505050505050505050660066006600660
    else if i=2 then 0x33335555666600005555555500000000666600006666
    else 0xff0ff00f0f00000ff00ff0000000000f0f00000f0f) x

def deg (x : Window 4) := sumI (fun j => flag j x)
def hot (x : Window 4) := if deg x = 0 then 0 else 1
def thin (x : Window 4) := if copies x = 1 then 1 else 0

def route (x : Window 4) :=
  (0x400002400000000000000000030000000000090000000004510114400100110008a0000000c80020c00880021021c40051cc02610100110208c0c40443011440c408c9000000010011000000010018020020c10000c80020000000022029c40051e00269010018000000000003000000000009000000010440012600000000020880c10000000000c00880000000000040000240000000020a40cc0443012600e00a49 >>> (6 * id4 x)) % 64

def via (x : Window 4) : Fin 4 := ⟨route x /16 % 4, by omega⟩
def letter (x : Window 4) : Cut :=
  if route x / 4 % 4 = 3 then none else some ⟨route x /4%4%3,by omega⟩
def issue (x : Window 4) : Fin 4 := ⟨route x %4,by omega⟩

def need (i : Fin 4) (x : Window 4) :=
  flag i x = 1 ∧ deg (put x i none) = 1 ∧
    allAt i (fun y => if pop y = 0 then 0 else base (deg y)) x < 258

instance (i : Fin 4) (x : Window 4) : Decidable (need i x) := by
  unfold need; infer_instance

set_option maxHeartbeats 6000000

theorem matrix (x : Window 4) :
    count (wide 4) x = pop x ∧ count (masks 4) x = copies x := by
  rcases x with ⟨a,b,c,d,⟨⟩⟩
  revert a b c d; decide +kernel

theorem flags (i : Fin 4) (x : Window 4) :
    field (wide 4) i x % 2 = flag i x := by
  rcases x with ⟨a,b,c,d,⟨⟩⟩
  revert a b c d i; decide +kernel

theorem rays (i : Fin 4) (x : Window 4) (h : flag i x = 1) :
    pop x ≤ 2 ∧ copies x = 0 ∧ pop (put x i none) = 0 := by
  rcases x with ⟨a,b,c,d,⟨⟩⟩
  revert h a b c d i; decide +kernel

theorem routes (x : Window 4) (h : hot x ≠ 0) :
    flag (via x) x = 1 ∧ need (issue x) (put x (via x) (letter x)) := by
  rcases x with ⟨a,b,c,d,⟨⟩⟩
  revert h a b c d; decide +kernel

theorem profile (x : Window 4) :
    (thin x ≠ 0 → hot x = 0 ∧ pop x = 0 ∧ copies x = 1) ∧
    (hot x = 0 → copies x % 2 = 1) := by
  rcases x with ⟨a,b,c,d,⟨⟩⟩
  revert a b c d; decide +kernel

theorem totals : census 1 1 hot = 120 ∧ census 1 1 thin = 132 := by decide +kernel

def center (i j : Fin 4) : Window 4 :=
  let e : Cut := some 0
  let a : Cut := some 1
  let b : Cut := some 2
  if i=0 ∧ j=1 then (a,e,e,e,())
  else if (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) then (e,e,e,b,())
  else if i=1 ∧ j=0 then (e,a,a,a,())
  else if (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) then (e,e,a,a,())
  else if (i=1 ∧ j=3) ∨ (i=3 ∧ j=1) then (e,e,b,a,())
  else if (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) then (e,e,e,a,())
  else (e,e,e,e,())

theorem cross (i j : Fin 4) (n : i ≠ j) :
    flag i (center i j) = 1 ∧ flag j (put (center i j) i none) ≠ flag j (center i j) := by
  revert n i j; decide +kernel

end Ternary.Active.Refine.Foot.Offset.WeakEx
