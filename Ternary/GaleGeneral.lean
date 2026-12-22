import Ternary.GaleLimit
import Ternary.Flare

/-! The unrestricted prefix: a one-sided estimate needing only shortfalls
below seven, with an explicit bound on those from the external family. -/
namespace Ternary.Gale
open Lower Chart DawnMix EmberPattern FlarePick GaleTie
set_option maxHeartbeats 3200000
variable {d : Nat} {A S M : List (Box (d+3))}

def shortage (A M : List (Box (d+3))) :=
  census 1 1 (fun x => 7-qty A M x)

private theorem localClip (d s q y : Nat) :
    8*y*d*q+280*y*s+280*d*s ≤
    40*y*(s*q)+56*y*d+2*y*d*(7-q)+2*y*((4*d-20*s)*q)+
      35*d*d+560*(s*s)+35*y*y := by
  have sq (a b : Nat) : 2*a*b ≤ a*a+b*b := by
    rcases Nat.le_total a b with h|h
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h;grind
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h;grind
  have e := sq d (4*s)
  by_cases a : 4*d ≤ 20*s
  · by_cases b : 7 ≤ q
    · have := Nat.mul_le_mul_left y (Nat.mul_le_mul_left (q-7) a)
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le b
      simp only [Nat.add_sub_cancel_left] at *
      grind
    have j := congrArg (fun z => z*(y*d)) (show q+(7-q)=7 by omega)
    have i := congrArg (fun z => z*(y*s)) (show q+(7-q)=7 by omega)
    rcases Nat.le_total d (4*s) with w|w
    · have k := Nat.mul_le_mul_left (q*y) w
      have := sq (4*s) (d+y)
      grind
    have k := Nat.mul_le_mul_left ((7-q)*y) w
    grind
  have := congrArg (fun z => z*(y*q)) (show 20*s+(4*d-20*s)=4*d by omega)
  have := Nat.mul_le_mul_left y (show 20*s ≤ 4*d by omega)
  grind

private theorem averaging (d y v s t w n D r : Nat)
    (a : 8*y*d*n+280*y*s+280*d*s ≤ 40*y*w+56*y*d*v+2*y*d*D+
      2*y*r+35*d*d*v+560*t+35*y*y*v)
    (f : 4*s=d*v) (g : 16*t=d*(d+3)*v) :
    8*y*d*n+14*y*d*v ≤ 40*y*w+2*y*d*D+2*y*r+(105*d+35*y*y)*v := by
  have := congrArg (fun z => z*(70*y+70*d)) f
  have := congrArg (fun z => 35*z) g
  grind

theorem general (lo : Floor (d+2)) (h : Mixed A M) (y : Nat) :
    254*y*d*4^d ≤ 32*y*d*2^d*(A.length+M.length) + 2*y*d*shortage A M +
      (905*d+43*y*y)*4^d + 8*y*d*2^d*(rare A+rare M) := by
  by_cases u : A.length+M.length ≤ 8*2^d
  · have a := census_mono 1 1 (fun x => localClip d (stars x) (qty A M x) y)
    simp only [census_add,census_const,census_mul,quantity,show 1+3*1=4 by rfl] at a
    have b := Nat.mul_le_mul_left (20*y) (faceBound lo h)
    have c := Nat.mul_le_mul_left ((100*d+y*y)*2^d) u
    have e := truncate A M y
    have m := averaging d y _ _ _ _ _ _ _ a (moments d).1 (moments d).2
    clear a
    unfold shortage
    rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at b m ⊢
    grind
  have := Nat.mul_le_mul_left (32*y*d*2^d) (show 8*2^d ≤ A.length+M.length by omega)
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]]
  grind

end Ternary.Gale
