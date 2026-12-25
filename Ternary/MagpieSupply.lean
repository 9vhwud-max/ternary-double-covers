import Ternary.MagpieAccount

/-! Joint payment across the three possible gaps of a triple. -/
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

theorem strip_bill (H : Hub L s o) (P : Strip L i j k)
    (a : 0 < Xij L i j) : Bill L s o i j k := by
  apply bill_of P.dist
  rw [net_zero L s o (i:=i) (j:=k) (k:=j) (fun e => by omega),
    P.left,P.right]
  have z := charge_zero (Xij L i j); have y := charge_zero 0
  unfold bothWays
  by_cases t : Xij L i j=2
  · have e := Nuthatch.two_strip H P t
    rw [Nuthatch.net_strip P,Nuthatch.net_strip P.rev,← net_strip P,← net_strip P.rev] at e
    have r : pot (Xij L i j)=1 := by rw [t]; rfl
    omega
  have g := P.joint H
  have q := base_cells H P.dist; have r := base_cells H P.rev.dist
  rw [net_strip P,net_strip P.rev,strip_offer P a,
    strip_offer P.rev (by rw [Xij_symm L j]; exact a)]
  rw [pot,ite_eq_right t]; omega

theorem loose_bill (H : Hub L s o) (U : Loose L i j k) : Bill L s o i j k := by
  have eq : Six (net L s o) i j k = 4*Six (ticket L s o) i j k := by
    unfold Six
    rw [net_loose U,net_loose U.swap,net_loose U.turn,net_loose U.swap.rev,
      net_loose U.turn.rev,net_loose U.rev,loose_offer U,loose_offer U.swap,
      loose_offer U.turn,loose_offer U.swap.rev,loose_offer U.turn.rev,loose_offer U.rev]
    omega
  have t : Six (due L) i j k=0 := by
    simp [Six,due,U.a,U.b,U.c,Xij_symm L j i,Xij_symm L k i,Xij_symm L k j,
      show charge 0 0=0 from rfl]
  have := U.cap H; have := extra_cost L i j k
  rw [Bill,eq,t]; omega

theorem positive_bill (H : Hub L s o) (D : Distinct i j k) (a : 0 < Xij L i j) :
    Bill L s o i j k := by
  by_cases q : Xij L i k = 0
  · by_cases r : Xij L j k = 0
    · exact strip_bill H ⟨D,q,r⟩ a
    · exact fork_bill D q a (by omega) s o
  by_cases r : Xij L j k = 0
  · rw [bill12]
    have t : 0 < Xij L j i := by rw [Xij_symm]; exact a
    exact fork_bill ⟨D.1.symm,D.2.2,D.2.1⟩ r t (by omega) s o
  apply bill_of D
  rw [net_zero L s o (i:=i) (j:=j) (k:=k) (fun e => q e.2),
    net_zero L s o (i:=j) (j:=i) (k:=k) (fun e => r e.2),
    net_zero L s o (i:=i) (j:=k) (k:=j) (fun e => by omega)]
  have := pay_triangle (Xij L i j) (Xij L i k) (Xij L j k)
  unfold bothWays; omega

theorem bill (H : Hub L s o) (i j k : Fin d) : Bill L s o i j k := by
  by_cases D : Distinct i j k
  · by_cases a : Xij L i j = 0
    · by_cases b : Xij L i k = 0
      · by_cases c : Xij L j k = 0
        · exact loose_bill H ⟨D.1,D.2.1,D.2.2,a,b,c⟩
        rw [bill12,bill23]
        exact positive_bill H ⟨D.2.2,D.1.symm,D.2.1.symm⟩ (by omega)
      rw [bill23]
      exact positive_bill H ⟨D.2.1,D.1,D.2.2.symm⟩ (by omega)
    exact positive_bill H D (by omega)
  have z (i j k : Fin d) (h : ¬ Distinct i j k) :
      net L s o i j k+due L i j k=0 := by
    rw [net_zero L s o fun t => h t.1,due,ite_eq_right (show ¬(i≠j ∧ i≠k ∧ j≠k) from h)]
  have a := z i j k D
  unfold Distinct at D z
  have := z j i k (by grind); have := z i k j (by grind)
  have := z k i j (by grind); have := z j k i (by grind); have := z k j i (by grind)
  unfold Bill Six; omega

theorem paid (H : Hub L s o) :
    5*sumT (net L s o)+10*sumT (due L) ≤
    5*sumT (reserveAt L)+10*sumT (credit L)+24*C L 3 := by
  have p := monoT (F:=fun i j k => 5*Six (net L s o) i j k+10*Six (due L) i j k)
    (G:=fun i j k => 5*Six (reserveAt L) i j k+10*Six (credit L) i j k+24*size3 L i j k)
    (bill H)
  rw [Myrtle.addT,Myrtle.addT,Myrtle.addT,Myrtle.mulT,Myrtle.mulT,Myrtle.mulT,Myrtle.mulT,
    Myrtle.mulT,six_total,six_total,six_total,six_total,size_total] at p
  omega

end Ternary.Magpie
