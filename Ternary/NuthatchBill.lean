import Ternary.NuthatchLevy

/-! The rank-three premium vanishes opposite a positive pair on the centre axis. -/
namespace Ternary.Nuthatch
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

def premium (L : List (Box d)) (s i j k : Fin d) :=
  if (s=k ∧ 0<Xij L i j) ∨ (s=i ∧ 0<Xij L j k) ∨ (s=j ∧ 0<Xij L i k)
  then 0 else size3 L i j k

theorem premium_le (L : List (Box d)) (s i j k : Fin d) :
    premium L s i j k ≤ size3 L i j k := by unfold premium; split <;> omega

theorem premium12 (L : List (Box d)) (s i j k : Fin d) :
    premium L s i j k = premium L s j i k := by
  unfold premium; rw [size12 L i j,Xij_symm L i j]; grind

theorem premium23 (L : List (Box d)) (s i j k : Fin d) :
    premium L s i j k = premium L s i k j := by
  unfold premium; rw [size23 L i j,Xij_symm L j k]; grind

def Bill (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (f : Fin d → Fin d)
    (i j k : Fin d) :=
  5*Six (net L s o) i j k ≤
    5*Six (budget L s f) i j k + 20*size3 L i j k + 4*premium L s i j k

theorem bill12 (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (f : Fin d → Fin d)
    (i j k : Fin d) : Bill L s o f i j k ↔ Bill L s o f j i k := by
  unfold Bill; rw [six12 _ i j,six12 _ i j,size12 _ i j,premium12 _ _ i j]

theorem bill23 (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (f : Fin d → Fin d)
    (i j k : Fin d) : Bill L s o f i j k ↔ Bill L s o f i k j := by
  unfold Bill; rw [six23 _ i j,six23 _ i j,size23 _ i j,premium23 _ _ i j]

theorem bill_of (D : Distinct i j k)
    (h : 5*(net L s o i j k + net L s o j i k + net L s o i k j) ≤
      5*(budget L s f i j k + budget L s f j k i + budget L s f i k j)
      + 10*count L i j k + 2*premium L s i j k) :
    Bill L s o f i j k := by
  unfold Distinct at D
  unfold Bill Six size3
  rw [ite_eq_left D,net_rev L s o k j i,net_rev L s o k i j,net_rev L s o j k i,
    budget_rev L s f j i k,budget_rev L s f k i j,budget_rev L s f k j i]
  omega

theorem fork_bill (F : Routing L s f) (D : Distinct i j k) (q : Xij L i k = 0)
    (a : 0 < Xij L i j) (b : 0 < Xij L j k) (o : Fin d → Z) :
    Bill L s o f i j k := by
  apply bill_of D
  rw [net_fork D q a b,wage,
    net_zero L s o (i:=j) (j:=i) (k:=k) (fun e => by omega),
    net_zero L s o (i:=i) (j:=k) (k:=j) (fun e => by omega)]
  have p := balance L s f D
  have r := balance L s f ⟨D.2.2,D.1.symm,D.2.1.symm⟩
  have z := fee_fit F D q a b; omega

end Ternary.Nuthatch
