import Ternary.GrebeSum

/-! Use the tilt also for nonempty windows. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Drake (tilt quota collect spend factor)
open Drake (due remit floor reconcile)

private def offset (L : List (Box d)) (i : Fin d) (c : Window d) :=
  tilt c * remit L i c
private def payout (L : List (Box d)) (i : Fin d) (c : Window d) :=
  if axis c i=none then sum3 (fun v => offset L i (child c i v)) else 0

private theorem move (L : List (Box d)) (i : Fin d) (c : Window d) :
    tilt c * due L i c ≤ payout L i c := by
  unfold due payout
  split
  · next a =>
    have ht (v : Fin 3) := Nat.mul_le_mul_right (remit L i (child c i v)) (Drake.rise c i a v)
    have := ht 0; have := ht 1; have := ht 2
    simp only [sum3,Nat.mul_add,offset]
    omega
  · simp

theorem local_bill (h : Double L) (c : Window d) :
    768*tilt c ≤ 384*(tilt c*(units L c).length) + sumI (fun i => payout L i c) := by
  have hs := sumI_mono (fun i => move L i c)
  rw [sumI_mul] at hs
  have ha := Nat.mul_le_mul_left (tilt c) (Drake.floor h c)
  grind

theorem account (P Q : Nat) (h : Double L) (q : Q≤P) :
    768*Q*census (d:=d) P Q tilt ≤
      P*(384*census P Q (fun c => tilt c*(units L c).length) +
        census P Q (fun c => tilt c*(quota L c*(units L c).length))) := by
  have hj (i : Fin d) : Q*census P Q (payout L i) ≤ P*census P Q (offset L i) := by
    unfold payout
    rw [transport]
    apply Nat.mul_le_mul_left
    apply census_mono
    intro c
    split <;> omega
  have hh := sumI_mono hj
  rw [sumI_mul,sumI_mul,← census_sumI P Q (payout L),← census_sumI P Q (offset L)] at hh
  simp only [offset,sumI_mul,reconcile] at hh
  have hu := census_mono P Q (local_bill h)
  rw [census_mul,census_add,census_mul] at hu
  have hm := Nat.mul_le_mul_left Q hu
  have ht := Nat.mul_le_mul_right (384*census P Q (fun c => tilt c*(units L c).length)) q
  grind

theorem accounts (P Q : Nat) (h : Double L) (q : Q≤P) :
    702*Q*census (d:=d) P Q tilt + P*census P Q (bank L (minor d)) ≤
      P*census P Q (bank L (major d)) := by
  have he (c : Window d) : bill L c =
      3*(tilt c*(quota L c*(units L c).length)) +
      1152*(tilt c*(units L c).length) := by unfold bill tax; grind
  have ht := total_bill P Q h
  rw [funext he,census_add,census_mul,census_mul] at ht
  have hm := Nat.mul_le_mul_left P ht
  have hv := account P Q h q
  grind

end Ternary.Grebe
