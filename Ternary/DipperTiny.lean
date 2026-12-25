import Ternary.DipperBill

/-! Charge every weight-two blank pair in addition to the standard row tax. -/
namespace Ternary.Dipper
open Lower Chart
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding gap
open Myrtle hiding premium
open Hazel Ibis Harrier Petrel

variable {A : List (Box 6)} {B : List (Box 5)} {s r i j k l : Fin 6} {o : Fin 6 → Z}
variable {v w : Z}

variable {d : Nat} {L : List (Box d)} {p q : Fin d}

def tiny (L : List (Box d)) (p q : Fin d) :=
  if Xi L p=0 ∧ Xi L q=0 ∧ Xij L p q=2 then 1 else 0

theorem tiny_cost (h : Double L) (p q : Fin d) :
    (tax L p q+tiny L p q)+(tax L q p+tiny L q p)≤Xij L p q := by
  have e : tiny L p q=tiny L q p := by
    unfold tiny; rw [Xij_symm L p q]; grind
  rw [←e]
  unfold tiny; split
  · next g =>
    have z : ¬shout L p q := by
      intro t; have := shout_cost t g.2.1; omega
    have y : ¬shout L q p := by
      intro t; have u := shout_cost t g.1; rw [Xij_symm] at u; omega
    simp [tax,g.1,g.2.1,g.2.2,z,y]
  simpa using tax_pair h p q

theorem tiny_price (h : Double L) (a : C L 0=0) (b : C L 1≤5) :
    2*blanks L+sumI (fun p => sumI (tiny L p))≤C L 2 := by
  have g (i : Fin d) : 2*quiet L i + sumI (tiny L i) ≤
      sumI (fun j => tax L i j + tiny L i j) := by
    rw [sumI_add]
    by_cases z : Xi L i=0
    · rw [quiet,ite_eq_left z]
      have := tax_row h z; omega
    simp [quiet,z]
  have t := (fund L (fun i => 2*quiet L i+sumI (tiny L i))
    (fun i j => tax L i j+tiny L i j) g (tiny_cost h)).1
  rw [sumI_add,sumI_mul] at t
  exact t

theorem no_tiny {u v : Fin 5} (h : Double B) (a : C B 0=0) (b : C B 1=5) (c : C B 2=7)
    (p : Xi B u=0) (q : Xi B v=0) (e : u≠v) : Xij B u v≠2 := by
  intro x
  have f := tiny_price h a (by omega)
  have r := blank_half h a
  have t := Myrtle.partition B
  have l := sum_two_le (fun i => sumI (tiny B i)) e
  have s := sumI_ge (tiny B u) v
  have z := sumI_ge (tiny B v) u
  rw [show tiny B u v=1 by simp [tiny,p,q,x]] at s
  rw [show tiny B v u=1 by simp [tiny,p,q,Xij_symm B v u,x]] at z
  omega

end Ternary.Dipper
