import Ternary.GaleTieLocal
import Ternary.LayerDefs

/-! Star moments, centered fluctuations, and the slack budget. -/
namespace Ternary.GaleTie
open Lower Chart DawnMix EmberPattern FlarePick SupportCode
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+3))}

theorem moments (d : Nat) :
    4*census 1 1 (fun x : Window d => stars x) = d*4^d ∧
    16*census 1 1 (fun x : Window d => stars x*stars x) = d*(d+3)*4^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [census,census]
    simp only [stars, ite_true, reduceCtorEq, ite_false, Nat.one_mul, Nat.add_mul,
      Nat.mul_add, Nat.mul_one, census_add, census_const, Nat.pow_succ,show 1+3*1=4 by rfl]
    grind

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
    6*y*d*q+192*y*s+24*d*s ≤
      24*y*(s*q)+48*y*d+3*d*d+48*(s*s)+3*y*y+2*y*d*e := by
  rcases Nat.le_total d (4*s) with k|k
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le k
    have f : d*q + 7*m ≤ 4*s*q := by have := Nat.mul_le_mul_right m l;rw [hm];grind
    have g := Nat.mul_le_mul_left (6*y) f
    have a := congrArg (fun r => r*y) hm
    have := sqBound (4*s) d y
    grind
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le k
  have g := Nat.mul_le_mul_left (2*y*m) u
  have := sqBound (4*s+m) (4*s) y
  grind

theorem fluctuations (h : Mixed A M) (p : Pairs A) (y : Nat) (x : Window d) :
    6*y*d*qty A M x+192*y*stars x+24*d*stars x ≤
      24*y*(stars x*qty A M x)+48*y*d+3*d*d+48*(stars x*stars x)+3*y*y+2*y*d*gap A M x := by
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

theorem quantity (A M : List (Box (d+3))) :
    census 1 1 (qty A M) = 2^d*(A.length+M.length) := by
  unfold qty data
  rw [census_add,marksTotal,marksTotal,Nat.mul_add]

theorem room (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A) :
    117*4^d+census 1 1 (gap A M) ≤ 15*(2^d*(A.length+M.length)) := by
  have a := census_mono 1 1 (fun x => Nat.le_of_eq (band h p x).1)
  rw [census_add,census_add,census_const,census_mul,census_mul,quantity,taxTotal,
      show 1+3*1=2*2 by rfl,Nat.mul_pow] at a
  have f := Nat.mul_le_mul_left (2^d) (alphaBudget lo h p)
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]]
  grind

private theorem centeredAux (d y m s r t e v : Nat)
    (a : 6*y*d*m+192*y*s+24*d*s ≤ 24*y*t+48*y*(d*v)+3*d*(d*v)+48*r+3*y*(y*v)+2*y*d*e)
    (f : 4*s=d*v) (g : 16*r=d*(d+3)*v) :
    6*y*d*m ≤ 24*y*t+(9*d+3*y*y)*v+2*y*d*e := by
  have := congrArg (fun z => z*(48*y+6*d)) f
  have := congrArg (fun z => z*3) g
  grind

theorem centered (h : Mixed A M) (p : Pairs A) (y : Nat) :
    6*y*d*(2^d*(A.length+M.length)) ≤
      24*y*census 1 1 (fun x => stars x*qty A M x)+(9*d+3*y*y)*4^d+
        2*y*d*census 1 1 (gap A M) := by
  have a := census_mono 1 1 (fluctuations h p y)
  simp only [census_add,census_mul,census_const,quantity,show 1+3*1=4 by rfl] at a
  exact centeredAux d y _ _ _ _ _ _ a (moments d).1 (moments d).2

end Ternary.GaleTie
