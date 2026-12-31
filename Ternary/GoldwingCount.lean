import Ternary.StonebirdDistinct

/-! Symmetries and concatenation for the profile count. -/
namespace Ternary.Goldwing
open Cycle Lift
set_option maxHeartbeats 6690000
set_option maxRecDepth 6696

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird

theorem swap_left (d i j k : Nat) :
    ways d i j k = ways d j i k := by
  induction d generalizing i j k with
  | zero => rfl
  | succ d ih =>
    rw [ways,ways,ih (i-1) j k,ih i (j-1) k,ih i j (k-1)]
    rw [Nat.add_comm (if 0<i then _ else 0)]

theorem swap_right (d i j k : Nat) :
    ways d i j k = ways d i k j := by
  induction d generalizing i j k with
  | zero => rfl
  | succ d ih =>
    rw [ways,ways,ih (i-1) j k,ih i (j-1) k,ih i j (k-1)]
    omega

theorem concat {n i j k : Nat} (e : i+j+k=n) (d a b c : Nat) :
    ways n i j k * ways d a b c ≤ ways (n+d) (i+a) (j+b) (k+c) := by
  induction n generalizing i j k with
  | zero =>
    have x : i=0 := by omega
    have y : j=0 := by omega
    have z : k=0 := by omega
    simp [x,y,z,ways]
  | succ n ih =>
    rw [Nat.succ_add,ways,ways,Nat.add_mul,Nat.add_mul]
    apply Nat.add_le_add
    · apply Nat.add_le_add
      · by_cases q : 0<i
        · rw [ite_eq_left q,ite_eq_left (by omega : 0<i+a),
            show i+a-1=i-1+a by omega]
          exact ih (by omega)
        simp [q]
      · by_cases q : 0<j
        · rw [ite_eq_left q,ite_eq_left (by omega : 0<j+b),
            show j+b-1=j-1+b by omega]
          exact ih (by omega)
        simp [q]
    by_cases q : 0<k
    · rw [ite_eq_left q,ite_eq_left (by omega : 0<k+c),
        show k+c-1=k-1+c by omega]
      exact ih (by omega)
    simp [q]

end Ternary.Goldwing
