import Ternary.GoosanderFloors

/-! Local floors and their projection to pressure transversals. -/
namespace Ternary.Goosander
open Lower Chart
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

open Chart.Step
variable {d : Nat} {L : List (Box d)}
open Browncreeper
def table : List Nat := [2,3,6,11,21,39,72,133,247]

def value (r : Nat) := table[r]?.getD 0

theorem valid (r : Nat) (n : r≤8) : Floor r (value r) := by
  match r with
  | 0 => exact zero
  | 1 => exact fun _ => one
  | 2 => exact fun _ => two
  | 3 => exact fun _ => three
  | 4 => exact fun _ => four
  | 5 => exact fun _ => five
  | 6 => exact fun _ => six
  | 7 => exact fun _ => seven
  | 8 => exact fun _ => eight
  | _+9 => omega

theorem pressure_price {r k : Nat} {A Q : List (Box (r+k))} {J : List (Fin (r+k))}
    (n : r≤8) (m : J.length≤r) (p : FlareCut.Balanced A) (h : Meets A Q J) :
    value r*2^k≤A.length+2*Q.length :=
  transversal (valid r n) k m p h

theorem strict (r : Nat) (n : r≤7) : 2^r<value r := by
  have a : ∀ i : Fin 8, 2^i.val<value i.val := by decide +kernel
  exact a ⟨r,by omega⟩

end Ternary.Goosander
