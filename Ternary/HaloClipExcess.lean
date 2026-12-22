import Ternary.HaloClipCutPrice
import Ternary.HaloVol
import Ternary.GaleGeneral

/-! Covariance for any prefix with the price of its short windows. -/
namespace Ternary.HaloClip
open Lower Chart DawnMix EmberPattern FlarePick GaleTie
set_option maxHeartbeats 3500000
variable {d : Nat} {A M : List (Box (d+3))}

def high (a : Nat) (A M : List (Box (d+3))) :=
  census 1 1 (fun x => qty A M x - a)

private theorem localHigh (a d s q y : Nat) :
    116*y*d*q+232*a*y*s+232*a*d*s ≤
    464*y*(s*q)+58*a*y*d+20*y*d*(q-a)+4*y*((24*d-116*s)*q)+
      29*a*d*d+464*a*(s*s)+29*a*y*y := by
  have sq (a b : Nat) : 2*a*b ≤ a*a+b*b := by
    rcases Nat.le_total a b with h|h
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h;grind
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h;grind
  have e := Nat.mul_le_mul_left a (sq d (4*s+y))
  rcases Nat.le_total a q with u|u
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le u
    have := Nat.mul_le_mul_left (4*y*m)
      (show 24*d ≤ 116*s+(24*d-116*s) by omega)
    simp only [Nat.add_sub_cancel_left]
    grind
  rcases Nat.le_total d (4*s) with w|w
  · have k := Nat.mul_le_mul_left (q*y) w
    have := Nat.mul_le_mul_left a (sq (4*s) (d+y))
    grind
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le u
  have k := Nat.mul_le_mul_left (m*y) w
  grind

private theorem averaging (a d y v s t w n H r : Nat)
    (g1 : 116*y*d*n+232*a*y*s+232*a*d*s ≤ 464*y*w+58*a*y*d*v+20*y*d*H+
      4*y*r+29*a*d*d*v+464*a*t+29*a*y*y*v)
    (f : 4*s=d*v) (g : 16*t=d*(d+3)*v) :
    116*y*d*n ≤ 464*y*w+20*y*d*H+4*y*r+(87*a*d+29*a*y*y)*v := by
  have := congrArg (fun z => z*(58*a*y+58*a*d)) f
  have := congrArg (fun z => 29*a*z) g
  grind

theorem threshold (lo : Floor (d+2)) (h : Mixed A M) (a y : Nat) :
    55680*y*d*4^d ≤ 6960*y*d*2^d*(A.length+M.length) + 400*y*d*high a A M +
      ((11136+1740*a)*d+25984+(3200+580*a)*y*y)*4^d+1920*y*d*2^d*(rare A+rare M) := by
  by_cases u : A.length+M.length ≤ 8*2^d
  · have f := census_mono 1 1 (fun x => localHigh a d (stars x) (qty A M x) y)
    simp only [census_add,census_const,census_mul,quantity,show 1+3*1=4 by rfl] at f
    have b := Nat.mul_le_mul_left (232*y) (faceBound lo h)
    have c := Nat.mul_le_mul_left ((1392*d+3248+(20*y)*(20*y))*2^d) u
    have e := truncate A M (20*y)
    have m := averaging a d y _ _ _ _ _ _ _ f (moments d).1 (moments d).2
    clear f
    unfold high
    rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at b m ⊢
    grind
  have := Nat.mul_le_mul_left (6960*y*d*2^d) (show 8*2^d ≤ A.length+M.length by omega)
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]]
  grind

end Ternary.HaloClip
