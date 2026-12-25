import Ternary.MagpieTables

/-! Keep both orientations of each charge on a triple. -/
namespace Ternary.Magpie
open Lower Chart
set_option maxHeartbeats 930000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

def due (L : List (Box d)) (i j k : Fin d) :=
  if i≠j ∧ i≠k ∧ j≠k then charge (Xij L i j) (Xij L i k) else 0

def credit (L : List (Box d)) (i j k : Fin d) :=
  if i≠j ∧ i≠k ∧ j≠k then offset (Xij L i j) (Xij L i k) else 0

def reserveAt (L : List (Box d)) (i j k : Fin d) :=
  if i≠j ∧ i≠k ∧ j≠k then pot (Xij L i j) else 0

def Bill (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :=
  5*Six (net L s o) i j k+10*Six (due L) i j k ≤
    5*Six (reserveAt L) i j k+10*Six (credit L) i j k+24*size3 L i j k

theorem bill12 (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    Bill L s o i j k ↔ Bill L s o j i k := by
  unfold Bill; simp only [six12 _ i j k,size12 L i j k]

theorem bill23 (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    Bill L s o i j k ↔ Bill L s o i k j := by
  unfold Bill; simp only [six23 _ i j k,size23 L i j k]

def bothWays (F : Nat → Nat → Nat) (p q r : Nat) :=
  F p q+F q p+F p r+F r p+F q r+F r q

theorem bill_of (D : Distinct i j k)
    (h : 5*(net L s o i j k+net L s o j i k+net L s o i k j+
        bothWays charge (Xij L i j) (Xij L i k) (Xij L j k)) ≤
      5*(pot (Xij L i j)+pot (Xij L i k)+pot (Xij L j k)+
        bothWays offset (Xij L i j) (Xij L i k) (Xij L j k))+12*count L i j k) :
    Bill L s o i j k := by
  unfold Bill Six size3 due credit reserveAt
  simp only [ite_eq_left (show i≠j ∧ i≠k ∧ j≠k from D),
    ite_eq_left (show j≠i ∧ j≠k ∧ i≠k from ⟨D.1.symm,D.2.2,D.2.1⟩),
    ite_eq_left (show i≠k ∧ i≠j ∧ k≠j from ⟨D.2.1,D.1,D.2.2.symm⟩),
    ite_eq_left (show k≠i ∧ k≠j ∧ i≠j from ⟨D.2.1.symm,D.2.2.symm,D.1⟩),
    ite_eq_left (show j≠k ∧ j≠i ∧ k≠i from ⟨D.2.2,D.1.symm,D.2.1.symm⟩),
    ite_eq_left (show k≠j ∧ k≠i ∧ j≠i from ⟨D.2.2.symm,D.2.1.symm,D.1.symm⟩),Xij_symm L j i,Xij_symm L k i,Xij_symm L k j,
    net_rev L s o k j i,net_rev L s o k i j,net_rev L s o j k i]
  unfold bothWays at h; omega

theorem fork_bill (D : Distinct i j k) (q : Xij L i k = 0) (a : 0<Xij L i j)
    (b : 0<Xij L j k) (s : Fin d) (o : Fin d → Z) : Bill L s o i j k := by
  apply bill_of D
  rw [net_fork D q a b,net_zero L s o (i:=j) (j:=i) (k:=k) (fun e => by omega),
    net_zero L s o (i:=i) (j:=k) (k:=j) (fun e => by omega),q]
  have z := pay_wedge a b (count L i j k)
  have r := charge_zero (Xij L i j)
  have t := charge_zero (Xij L j k)
  unfold bothWays; omega

end Ternary.Magpie
