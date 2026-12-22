import Ternary.HaloClipGeneral

/-! Capping the contribution of windows with exceptionally many marks. -/
namespace Ternary.HaloClip
open Lower Chart DawnMix EmberPattern FlarePick SupportCode GaleTie
set_option maxHeartbeats 3400000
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
    174*y*d*q+5568*y*s+696*d*s ≤
      696*y*(s*q)+1392*y*d+87*d*d+1392*(s*s)+87*y*y+10*y*d*e+6*y*((24*d-116*s)*q) := by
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
  · have := Nat.mul_le_mul_left (174*y*m) w
    grind
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le w
  have e1 := Nat.mul_le_mul_left (10*y*(4*s+m)) (show 3*a ≤ e by omega)
  have e2 := Nat.mul_le_mul_left (6*y*a)
    (show 29*m ≤ 5*(4*s+m)+(24*(4*s+m)-116*s) by omega)
  grind

theorem capped (h : Mixed A M) (p : Pairs A) (y : Nat) (x : Window d) :
    174*y*d*qty A M x+5568*y*stars x+696*d*stars x ≤
      696*y*(stars x*qty A M x)+1392*y*d+87*d*d+1392*(stars x*stars x)+87*y*y+10*y*d*GaleTie.gap A M x+
        6*y*((24*d-116*stars x)*qty A M x) := by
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
    (a : 174*y*d*m+5568*y*s+696*d*s ≤ 696*y*t+1392*y*(d*v)+87*d*(d*v)+1392*r+87*y*(y*v)+10*y*d*e+6*y*j)
    (f : 4*s=d*v) (g : 16*r=d*(d+3)*v) :
    174*y*d*m ≤ 696*y*t+(261*d+87*y*y)*v+10*y*d*e+6*y*j := by
  have := congrArg (fun z => z*(1392*y+174*d)) f
  have := congrArg (fun z => z*87) g
  grind


theorem clipped (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A) (y : Nat) :
    71280*y*d*2^d ≤ 8960*y*d*(A.length+M.length)+(14616*d+25984+4360*y*y)*2^d+
      1920*y*d*(rare A+rare M) := by
  by_cases u : A.length+M.length ≤ 8*2^d
  · have a := census_mono 1 1 (capped h p y)
    simp only [census_add,census_mul,census_const,quantity,show 1+3*1=4 by rfl] at a
    have t := centeredAux d y _ _ _ _ _ _ _ a (moments d).1 (moments d).2
    clear a
    have b := Nat.mul_le_mul_left (348*y) (faceBound lo h)
    have c := Nat.mul_le_mul_left ((1392*d+3248+(20*y)*(20*y))*2^d) u
    have e := truncate A M (20*y)
    have g := Nat.mul_le_mul_left (10*y*d) (room lo h p)
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at b t g
    grind
  have := Nat.mul_le_mul_left (8960*y*d) (show 8*2^d ≤ A.length+M.length by omega)
  grind

end Ternary.HaloClip
