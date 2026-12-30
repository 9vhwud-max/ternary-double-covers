import Ternary.BluethroatGraph
import Ternary.RosefinchStrict

/-! Two parity lanes inside physical strips. -/
namespace Ternary.Rockthrush
open Lower Chart
set_option maxHeartbeats 5280000
set_option maxRecDepth 5286

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}

/-- Only physical letters are admitted in a fixed column. -/
def port : Option Side → Cut → Nat
  | none, _ => 1
  | some _, none => 0
  | some s, some a => s.hit a

def singles : {d : Nat} → Sheet d → Nat
  | 0, _ => 0
  | _+1, e => singles e.2 + (match e.1 with | none => 0 | some s => zed s)

/-- Even or odd number of stars, restricted to the physical strip. -/
def lamp : {d : Nat} → Sheet d → Bool → Window d → Nat
  | 0, _, t, _ => if t then 0 else 1
  | _+1, e, t, w => port e.1 w.1 * lamp e.2 (if w.1=none then !t else t) w.2

def strip (e : Sheet d) (w : Window d) := lamp e false w + lamp e true w

def scan (e : Sheet d) (t : Bool) (g : Window d → Nat) :=
  census 1 1 (fun w => lamp e t w * g w)

theorem strip_succ (e : Sheet (d+1)) (w : Window (d+1)) :
    strip e w=port e.1 w.1 * strip e.2 w.2 := by
  simp only [strip,lamp,Nat.mul_add]
  split <;> simp [Nat.add_comm]

theorem port01 (a : Option Side) (u : Cut) : port a u=0 ∨ port a u=1 := by
  cases a <;> cases u <;> simp [port]
  apply side01

theorem strip01 (e : Sheet d) (w : Window d) : strip e w=0 ∨ strip e w=1 := by
  induction d with
  | zero => exact Or.inr rfl
  | succ d ih =>
    rw [strip_succ]
    rcases port01 e.1 w.1 with h|h <;> simp [h,ih e.2 w.2]

theorem scan_split (e : Sheet (d+1)) (t : Bool) (g : Window (d+1) → Nat) :
    scan e t g=port e.1 none * scan e.2 (!t) (fun z => g (none,z)) +
      (port e.1 (some 0) * scan e.2 t (fun z => g (some 0,z)) +
       port e.1 (some 1) * scan e.2 t (fun z => g (some 1,z)) +
       port e.1 (some 2) * scan e.2 t (fun z => g (some 2,z))) := by
  simp only [scan,census,lamp,Nat.one_mul,census_add,ite_true,reduceCtorEq,
    ite_false,Nat.mul_assoc,census_mul]

theorem scan_mul (e : Sheet d) (t : Bool) (a : Nat) (g : Window d → Nat) :
    scan e t (fun w => a*g w)=a*scan e t g := by
  unfold scan
  simp only [Nat.mul_left_comm (lamp e t _) a,census_mul]

theorem scan_add (e : Sheet d) (t : Bool) (g h : Window d → Nat) :
    scan e t (fun w => g w+h w)=scan e t g+scan e t h := by
  simp only [scan,Nat.mul_add,census_add]

theorem scan_zero (e : Sheet d) (t : Bool) : scan e t (fun _ => 0)=0 := by
  simp [scan,census_const]

end Ternary.Rockthrush
