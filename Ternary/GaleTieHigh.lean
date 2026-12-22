import Ternary.GaleTieClip

/-! Capping the contribution of windows with exceptionally many marks. -/
namespace Ternary.GaleTie
open Lower Chart DawnMix EmberPattern FlarePick SupportCode
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+3))}

private theorem sqBound (u v y : Nat) :
    2*y*u + 2*u*v ≤ u*u + v*v + y*y + 2*y*v := by
  rcases Nat.le_total (v+y) u with h|h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h;grind
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
  have := congrArg (fun k => k*k) hm
  have := congrArg (fun k => k*u) hm
  have := congrArg (fun k => k*m) hm
  grind

private theorem localMoment (d s y q e : Nat) (l : 7 ≤ q) (u : 3*q ≤ 27+e) :
    30*y*d*q+960*y*s+120*d*s ≤
      120*y*(s*q)+240*y*d+15*d*d+240*(s*s)+15*y*y+2*y*d*e+6*y*((4*d-20*s)*q) := by
  rcases Nat.le_total d (4*s) with k|k
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le k
    have f : d*q + 7*m ≤ 4*s*q := by have := Nat.mul_le_mul_right m l;rw [hm];grind
    have g := Nat.mul_le_mul_left (6*y) f
    have a := congrArg (fun r => r*y) hm
    have := sqBound (4*s) d y
    grind
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le k
  have := sqBound (4*s+m) (4*s) y
  rcases Nat.le_total q 9 with w|w
  · have := Nat.mul_le_mul_left (30*y*m) w
    grind
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le w
  have e1 := Nat.mul_le_mul_left (2*y*(4*s+m)) (show 3*a ≤ e by omega)
  have e2 := Nat.mul_le_mul_left (6*y*a)
    (show 5*m ≤ (4*s+m)+(4*(4*s+m)-20*s) by omega)
  grind

theorem capped (h : Mixed A M) (p : Pairs A) (y : Nat) (x : Window d) :
    30*y*d*qty A M x+960*y*stars x+120*d*stars x ≤
      120*y*(stars x*qty A M x)+240*y*d+15*d*d+240*(stars x*stars x)+15*y*y+2*y*d*gap A M x+
        6*y*((4*d-20*stars x)*qty A M x) := by
  have a : wide A first := fun b n => (p b n).1
  have b : wide A second := fun b n => (p b n).2.1
  have c : wide A third := fun b n => (p b n).2.2
  have h0 := rows h x
  have q := bands a b c h0
  have f := splitCost M x
  have u1 := (prices a b c h0).1
  have v1 := (prices b c a (turn h0)).1
  have w1 := (prices c a b (turn (turn h0))).1
  have g := (band h p x).1
  unfold planeSum at f
  apply localMoment
  · unfold qty data;omega
  omega


private theorem centeredAux (d y m s r t e v j : Nat)
    (a : 30*y*d*m+960*y*s+120*d*s ≤ 120*y*t+240*y*(d*v)+15*d*(d*v)+240*r+15*y*(y*v)+2*y*d*e+6*y*j)
    (f : 4*s=d*v) (g : 16*r=d*(d+3)*v) :
    30*y*d*m ≤ 120*y*t+(45*d+15*y*y)*v+2*y*d*e+6*y*j := by
  have := congrArg (fun z => z*(240*y+30*d)) f
  have := congrArg (fun z => z*15) g
  grind


theorem centeredSharp (h : Mixed A M) (p : Pairs A) (y : Nat) :
    30*y*d*(2^d*(A.length+M.length)) ≤
      120*y*census 1 1 (fun x => stars x*qty A M x)+(45*d+15*y*y)*4^d+
      2*y*d*census 1 1 (gap A M) + 3*(100*d+y*y)*(2^d*(A.length+M.length)) +
      24*y*d*2^d*(rare A+rare M) := by
  have a := census_mono 1 1 (capped h p y)
  simp only [census_add,census_mul,census_const,quantity,show 1+3*1=4 by rfl] at a
  have t := centeredAux d y _ _ _ _ _ _ _ a (moments d).1 (moments d).2
  have := Nat.mul_le_mul_left 3 (truncate A M y)
  grind

end Ternary.GaleTie
