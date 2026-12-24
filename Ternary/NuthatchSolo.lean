import Ternary.NuthatchBill

/-! One-edge and loose triples, keeping the unused part of the premium. -/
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

theorem strip_fee (F : Routing L s f) (P : Strip L i j k) :
    fee L s f i j k = 0 ∨ (Xij L i j=2 ∧ k ≠ s ∧ fee L s f i j k=1) := by
  have t := pick_off F (i:=i) (k:=k) (by rw [P.left]; decide)
  have r := pick_off F (i:=j) (k:=k) (by rw [P.right]; decide)
  unfold fee toll hint; rw [t,r,P.left,P.right]; grind

theorem strip_bill (H : Hub L s o) (F : Routing L s f) (P : Strip L i j k)
    (a : 0 < Xij L i j) : Bill L s o f i j k := by
  apply bill_of P.dist
  rw [net_zero L s o (i:=i) (j:=k) (k:=j) (fun e => by omega),Nat.add_zero]
  have e := balance L s f P.dist
  rcases strip_fee F P with h|⟨c,z,b⟩
  · have q := base_cells H P.dist
    have r := base_cells H P.rev.dist
    have g := P.joint H
    rw [net_strip P,net_strip P.rev,strip_offer P a,
      strip_offer P.rev (by rw [Xij_symm L j]; exact a)]
    omega
  have u : premium L s i j k = count L i j k := by
    simp [premium,P.left,P.right,z.symm,size3,P.dist.1,P.dist.2.1,P.dist.2.2]
  have t := two_strip H P c
  rw [c,show rate 2=2 by decide] at e; omega

theorem loose_bill (H : Hub L s o) (U : Loose L i j k) (f : Fin d → Fin d) :
    Bill L s o f i j k := by
  have eq : Six (net L s o) i j k = 4*Six (ticket L s o) i j k := by
    unfold Six
    rw [net_loose U,net_loose U.swap,net_loose U.turn,net_loose U.swap.rev,
      net_loose U.turn.rev,net_loose U.rev,loose_offer U,loose_offer U.swap,
      loose_offer U.turn,loose_offer U.swap.rev,loose_offer U.turn.rev,loose_offer U.rev]
    omega
  have t : premium L s i j k = size3 L i j k := by simp [premium,U.a,U.b,U.c]
  have := U.cap H; have := extra_cost L i j k
  rw [Bill,eq,t]; omega

end Ternary.Nuthatch
