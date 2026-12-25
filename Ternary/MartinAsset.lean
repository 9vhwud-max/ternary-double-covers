import Ternary.MartinRow

/-! Switch to the slope d minus two before summing over the vertices. -/
namespace Ternary.Martin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie
theorem asset (hd : 10≤d) (p : Nat) :
    8*present p+d*pot p+8*red p+(d-10)*(unit p+two p) ≤
      (d-2)*p+2*pot p+8*heavy p := by
  have c : pot p+(unit p+two p)≤p := by unfold pot rate unit two; grind
  have q := Nat.mul_le_mul_left (d-10) c
  rw [Nat.mul_add] at q
  have a : 10*pot p+(d-10)*pot p=d*pot p := by rw [←Nat.add_mul,Nat.add_sub_of_le hd]
  have b : 8*p+(d-10)*p=(d-2)*p := by rw [←Nat.add_mul,show 8+(d-10)=d-2 by omega]
  have e : 8*present p+10*pot p+8*red p≤8*p+2*pot p+8*heavy p := by
    unfold present pot rate red heavy; grind
  omega

theorem assets (hd : 10≤d) (H : Hub L s o) :
    plane (seen L s) + sumT (reserveAt L)+8*mass L red+4*degree L heavy s+
    2*((d-8)*(degree L unit s+degree L two s)) ≤
    2*((d-2)*C L 2)+8*mass L heavy := by
  have t := sumI_mono fun i => sumI_mono fun j => asset hd (Xij L i j)
  simp only [sumI_add,sumI_mul,sum_Xij] at t
  change 8*mass L present+d*mass L pot+8*mass L red+(d-10)*(mass L unit+mass L two) ≤
    (d-2)*(2*C L 2)+2*mass L pot+8*mass L heavy at t
  rw [Nat.mul_left_comm (d-2) 2,unit_mass H] at t
  have := seen_mass L s
  have := reserve_sum L
  have := split_present L s
  have h := half L (w₀:=two) rfl s
  have u := Nat.mul_le_mul_left (d-10)
    (show 2*(degree L unit s+degree L two s)≤2*degree L unit s+mass L two by omega)
  rw [Nat.mul_left_comm (d-10) 2] at u
  have e : (d-8)*(degree L unit s+degree L two s) =
      2*(degree L unit s+degree L two s)+(d-10)*(degree L unit s+degree L two s) := by
    rw [←Nat.add_mul,show 2+(d-10)=d-8 by omega]
  omega

end Ternary.Martin
