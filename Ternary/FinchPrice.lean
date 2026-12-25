import Ternary.FinchParcel

/-! A symmetric price determined by the four support multiplicities and the centre. -/
namespace Ternary.Finch
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie

def single (p z q : Nat) :=
  if p=2 ∧ q≤2 then 2*q+z
  else if z=0 then min 12 (parcel (p+2*q))
  else rate p+2*q

def charge3 (arms p z q : Nat) :=
  if arms=0 then 4*min 3 (q-2)
  else if arms=1 then single p z q
  else if arms=2 then 2*((p+2*q)/3)
  else 0

def mark (s i j : Fin d) (p : Nat) := (base s i+base s j)*present p

def price (L : List (Box d)) (s i j k : Fin d) :=
  let a := Xij L i j
  let b := Xij L i k
  let c := Xij L j k
  charge3 (present a+present b+present c) (a+b+c)
    (mark s i j a+mark s i k b+mark s j k c) (count L i j k)

def Budget (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :=
  Six (net L s o) i j k ≤ 2*price L s i j k

theorem mark_rev (s i j : Fin d) (a : Nat) : mark s i j a = mark s j i a := by
  unfold mark; rw [Nat.add_comm]

theorem price12 (L : List (Box d)) (s i j k : Fin d) :
    price L s i j k = price L s j i k := by
  have e : count L j i k = count L i j k := by unfold count; rw [cube12 j i]
  simp only [price,Xij_symm L j i,mark_rev s j i,e]
  congr 1 <;> omega

theorem price23 (L : List (Box d)) (s i j k : Fin d) :
    price L s i j k = price L s i k j := by
  have e : count L i k j = count L i j k := by unfold count; rw [cube23 i k]
  simp only [price,Xij_symm L k j,mark_rev s k j,e]
  congr 1 <;> omega

theorem flip12 (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    Budget L s o i j k ↔ Budget L s o j i k := by
  unfold Budget; simp only [six12 _ i j k,price12 L s i j k]

theorem flip23 (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    Budget L s o i j k ↔ Budget L s o i k j := by
  unfold Budget; simp only [six23 _ i j k,price23 L s i j k]

theorem budget_of (h : net L s o i j k+net L s o j i k+net L s o i k j ≤ price L s i j k) :
    Budget L s o i j k := by
  unfold Budget Six
  rw [net_rev L s o k j i,net_rev L s o k i j,net_rev L s o j k i]
  omega

end Ternary.Finch
