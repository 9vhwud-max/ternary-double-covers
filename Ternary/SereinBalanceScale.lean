import Ternary.SereinAveragePreserve

/-! Integer prices depending only on the remaining number of rows. -/
namespace Ternary.SereinBalance
open Cycle Lift
set_option maxHeartbeats 11320000
set_option maxRecDepth 11326

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {r : Nat}
open SereinEntry (Linear Free Iso Orth Frame)
variable {U : G k → V (n+1)} {P : V (n+1) → G n}
open SereinTail (Probe Good)
open SereinDual (Hit)
open SereinCount (Allowed Keep mass kept lost)
open SereinAverage (adv)
def high (r : Nat) := 4*(N r*N r)
def room (r : Nat) := high r - 1
def gain (r : Nat) := high r - 4*N r

theorem pos (k : Nat) : 0<N k := Nat.pow_pos (by omega)

theorem room_pos (r : Nat) : 0<room r := by
  have := Nat.mul_pos (pos r) (pos r)
  unfold room high
  omega

theorem ambient (h : k+r=n) :
    N (n+1)*N (n+1)=N k*(high r*N k) := by
  subst n
  unfold high N
  rw [Nat.pow_succ,Nat.pow_add,show (4:Nat)=2*2 by decide]
  ac_rfl

theorem normalize {a b : Nat} (h : k+r=n)
    (z : N k*a+N k*(b*N k)=N (n+1)*N (n+1)) : a=(high r-b)*N k := by
  rw [←Nat.mul_add,ambient h] at z
  have y := Nat.eq_of_mul_eq_mul_left (pos k) z
  rw [Nat.sub_mul,←y,Nat.add_sub_cancel]

end Ternary.SereinBalance
