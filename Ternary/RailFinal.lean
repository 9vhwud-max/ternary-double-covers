import Ternary.RailFirst

/-! Charges for the last seven four-sets. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {A : List (Box 6)} {i j k l r s : Fin 6}

theorem Plan.pay_ikrs (H : Plan A i j k l r s) :
    4*(ticket A i k s r+ticket A i r s k+ticket A k r s i) ≤ 5*quad A i k r s := by
  have F : Four i k r s := ⟨H.ik,H.ir,H.is',H.kr,H.ks,H.rs⟩
  have z : sources A i k r s=0 := by
    unfold sources; rw [H.tiks,H.tirs,H.tkrs]
  have p := mixed_cost H.double H.early F H.fikr z
  exact p

theorem Plan.pay_ilrs (H : Plan A i j k l r s) :
    4*(ticket A i l r s+ticket A i r s l+ticket A l r s i) ≤ 5*quad A i l r s := by
  have F : Four i l s r := ⟨H.il,H.is',H.ir,H.ls,H.lr,H.rs.symm⟩
  have z : sources A i l s r=0 := by
    unfold sources; rw [count23 A i s r,count23 A l s r,H.tilr,H.tirs,H.tlrs]
  have p := mixed_cost H.double H.early F H.fils z
  unfold quad at p ⊢
  rw [ticket23 A i s r l,ticket23 A l s r i,top34 i l s r] at p
  exact p

theorem Plan.pay_jklr (H : Plan A i j k l r s) :
    4*(ticket A j k l r+ticket A j k r l+ticket A k l r j) ≤ 5*quad A j k l r := by
  have F : Four j l r k := ⟨H.jl,H.jr,H.jk,H.lr,H.kl.symm,H.kr.symm⟩
  have z : sources A j l r k=0 := by
    unfold sources; rw [count23 A j l k,count23 A j r k,count23 A l r k,count12 A l k r,H.tjkl,
      H.tjkr,H.tklr]
  have p := mixed_cost H.double H.early F H.fjlr z
  unfold quad at p ⊢
  rw [ticket23 A j l k r,ticket23 A j r k l,ticket23 A l r k j,ticket12 A l k r j,
      top34 j l r k,top23 j l k r] at p
  exact p

theorem Plan.pay_jkls (H : Plan A i j k l r s) :
    4*(ticket A j k l s+ticket A j l s k+ticket A k l s j) ≤ 5*quad A j k l s := by
  have F : Four j k s l := ⟨H.jk,H.js,H.jl,H.ks,H.kl,H.ls.symm⟩
  have z : sources A j k s l=0 := by
    unfold sources; rw [count23 A j s l,count23 A k s l,H.tjkl,H.tjls,H.tkls]
  have p := mixed_cost H.double H.early F H.fjks z
  unfold quad at p ⊢
  rw [ticket23 A j s l k,ticket23 A k s l j,top34 j k s l] at p
  exact p

theorem Plan.pay_jkrs (H : Plan A i j k l r s) :
    4*(ticket A j k r s+ticket A j r s k+ticket A k r s j) ≤ 5*quad A j k r s := by
  have F : Four j k s r := ⟨H.jk,H.js,H.jr,H.ks,H.kr,H.rs.symm⟩
  have z : sources A j k s r=0 := by
    unfold sources; rw [count23 A j s r,count23 A k s r,H.tjkr,H.tjrs,H.tkrs]
  have p := mixed_cost H.double H.early F H.fjks z
  unfold quad at p ⊢
  rw [ticket23 A j s r k,ticket23 A k s r j,top34 j k s r] at p
  exact p

theorem Plan.pay_jlrs (H : Plan A i j k l r s) :
    4*(ticket A j l s r+ticket A j r s l+ticket A l r s j) ≤ 5*quad A j l r s := by
  have F : Four j l r s := ⟨H.jl,H.jr,H.js,H.lr,H.ls,H.rs⟩
  have z : sources A j l r s=0 := by
    unfold sources; rw [H.tjls,H.tjrs,H.tlrs]
  have p := mixed_cost H.double H.early F H.fjlr z
  exact p

theorem Plan.pay_klrs (H : Plan A i j k l r s) :
    3*(ticket A k l r s+ticket A k l s r+ticket A k r s l+ticket A l r s k) ≤ 4*quad A k l r s := by
  have F : Four k l r s := ⟨H.kl,H.kr,H.ks,H.lr,H.ls,H.rs⟩
  have z : sources A k l r s=0 := by
    unfold sources; rw [H.tkls,H.tkrs,H.tlrs]
  have p := pure_cost H.double H.early F H.tklr z
  exact p

end Ternary.Rail
