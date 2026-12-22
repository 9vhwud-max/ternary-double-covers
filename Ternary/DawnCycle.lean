import Ternary.CometCore
import Ternary.Cycle

/-! A four-register transfer calculation for the odd trace weight
of the twisted cycle. All state tests are finite kernel decisions. -/
namespace Ternary.Dawn
open Lower Cycle CometCore
set_option maxHeartbeats 2500000

variable {d : Nat}

structure Reg where
  a : Nat
  b : Nat
  u : Nat
  v : Nat
  deriving DecidableEq

def reg (x : Window d) : Reg :=
  ⟨total (single true false d) (vol x) % 4, total (single true true d) (vol x) % 4,
   total (solid (stay false) d) (vol x) % 4, total (solid (stay true) d) (vol x) % 4⟩

def advance (s : Cut) (z : Reg) : Reg :=
  let p := overlap s (stay false)
  let q := overlap s (stay true)
  let t := overlap s (.omitOne 2)
  ⟨(p*z.a+t*z.v)%4,(q*z.b+t*z.u)%4,(p*z.u)%4,(q*z.v)%4⟩

theorem frontSum (s : Cut) (b : Side) (L : List (Box d)) (x : Window d) :
    total (front b L) (vol (d:=d+1) (s,x)) = overlap s b * total L (vol x) := by
  induction L with
  | nil => exact (Nat.mul_zero _).symm
  | cons c L ih =>
    change overlap s b * vol x c + total (front b L) (vol (d:=d+1) (s,x)) = _
    rw [ih,total_cons,Nat.mul_add]

theorem sumJoin (A B : List (Box d)) (x : Window d) :
    total (A++B) (vol x) = total A (vol x) + total B (vol x) := by
  simp [total]

private theorem mulR (p a : Nat) : p*a % 4 = p*(a%4)%4 := by
  rw [Nat.mul_mod p a,Nat.mul_mod p (a%4),Nat.mod_mod]

private theorem twoR (p a t v : Nat) :
    (p*a+t*v)%4 = (p*(a%4)+t*(v%4))%4 := by
  rw [Nat.add_mod,Nat.add_mod (p*(a%4)),mulR p a,mulR t v]

theorem step (s : Cut) (x : Window d) :
    reg (d:=d+1) (s,x) = advance s (reg x) := by
  simp only [reg,single,solid,advance,frontSum,Bool.not_true,Bool.not_false,ite_true]
  rw [sumJoin (d:=d+1) _ _ (s,x),sumJoin (d:=d+1) _ _ (s,x),frontSum,frontSum,frontSum,frontSum]
  congr 1 <;> first | apply twoR | apply mulR

def states : List Reg :=
  [⟨0,0,1,1⟩,⟨1,1,0,1⟩,⟨1,1,1,0⟩,⟨2,0,0,0⟩,⟨0,2,0,0⟩,
   ⟨2,0,0,2⟩,⟨0,2,2,0⟩,⟨2,0,2,0⟩,⟨0,2,0,2⟩,⟨2,2,0,2⟩,
   ⟨2,2,2,0⟩,⟨2,2,2,2⟩,⟨0,0,0,0⟩]

def fixed (z : Reg) := if z.u=1 ∧ z.v=1 then 1 else 0
def either (z : Reg) := if z.u=1 ∨ z.v=1 then 1 else 0
def double (z : Reg) := if z.u=2 ∧ z.v=2 then 1 else 0
def on (z : Reg) := (z.a+z.b)/2 % 2

def run (f : Reg → Nat) (z : Reg) :=
  f (advance none z) + (f (advance (some 0) z) +
    f (advance (some 1) z) + f (advance (some 2) z))

private theorem stable : ∀ z ∈ states, ∀ s : Cut, advance s z ∈ states := by
  intro z h s
  cases s with
  | none => revert z;decide +kernel
  | some i => revert i z;decide +kernel

theorem reachable (x : Window d) : reg x ∈ states := by
  induction d with
  | zero => exact List.mem_cons_self ..
  | succ d ih =>
    rw [show x = (x.1,x.2) by rfl, step]
    exact stable _ (ih x.2) _

theorem transfer : ∀ z ∈ states,
    run fixed z = fixed z ∧ run either z = 2*either z + fixed z ∧
    run double z = double z + fixed z ∧ run on z = 2*on z + 2*either z + 2*double z := by
  decide +kernel

def pop (d : Nat) (f : Reg → Nat) := census 1 1 (d:=d) (fun x => f (reg x))

private theorem shift (d : Nat) (f : Reg → Nat) :
    pop (d+1) f = census 1 1 (d:=d) (fun x => run f (reg x)) := by
  unfold pop
  rw [census]
  simp only [Nat.one_mul,step,run]

theorem counts (d : Nat) : pop d fixed = 1 ∧ pop d either + 1 = 2*2^d ∧
    pop d double = d ∧ pop d on + 2*d = 2*d*2^d := by
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    have a (x : Window d) := transfer (reg x) (reachable x)
    have f := funext fun x => (a x).1
    have e := funext fun x => (a x).2.1
    have b := funext fun x => (a x).2.2.1
    have g := funext fun x => (a x).2.2.2
    rw [shift,shift,shift,shift,f,e,b,g]
    simp only [census_add,census_mul,Nat.pow_succ]
    unfold pop at ih
    grind

theorem bitEq (x : Window d) : bit (wide d) x = on (reg x) := by
  rw [bit,wide,sumJoin]
  unfold on reg
  simp only
  omega

theorem weightWide (d : Nat) :
    weight (wide d) + 2*d = 2*d*2^d := by
  rw [CometCore.weight,funext (bitEq (d:=d))]
  exact (counts d).2.2.2

end Ternary.Dawn
