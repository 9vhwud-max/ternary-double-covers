import Ternary.RailGapsLast

/-! Charges for the first eight four-sets. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {A : List (Box 6)} {i j k l r s : Fin 6}

theorem Plan.pay_ijkl (H : Plan A i j k l r s) :
    3*(ticket A i j k l+ticket A i j l k+ticket A i k l j+ticket A j k l i) ≤ 4*quad A i j k l := by
  have F : Four i j k l := ⟨H.ij,H.ik,H.il,H.jk,H.jl,H.kl⟩
  have z : sources A i j k l=0 := by
    unfold sources; rw [H.tijl,H.tikl,H.tjkl]
  have p := pure_cost H.double H.early F H.tijk z
  exact p

theorem Plan.pay_ijkr (H : Plan A i j k l r s) :
    4*(ticket A i j k r+ticket A i j r k+ticket A j k r i) ≤ 5*quad A i j k r := by
  have F : Four i k r j := ⟨H.ik,H.ir,H.ij,H.kr,H.jk.symm,H.jr.symm⟩
  have z : sources A i k r j=0 := by
    unfold sources; rw [count23 A i k j,count23 A i r j,count23 A k r j,count12 A k j r,H.tijk,
      H.tijr,H.tjkr]
  have p := mixed_cost H.double H.early F H.fikr z
  unfold quad at p ⊢
  rw [ticket23 A i k j r,ticket23 A i r j k,ticket23 A k r j i,ticket12 A k j r i,
      top34 i k r j,top23 i k j r] at p
  exact p

theorem Plan.pay_ijks (H : Plan A i j k l r s) :
    4*(ticket A i j k s+ticket A i j s k+ticket A i k s j) ≤ 5*quad A i j k s := by
  have F : Four j k s i := ⟨H.jk,H.js,H.ij.symm,H.ks,H.ik.symm,H.is'.symm⟩
  have z : sources A j k s i=0 := by
    unfold sources; rw [count23 A j k i,count12 A j i k,count23 A j s i,count12 A j i s,count23 A k s i,
      count12 A k i s,H.tijk,H.tijs,H.tiks]
  have p := mixed_cost H.double H.early F H.fjks z
  unfold quad at p ⊢
  rw [ticket23 A j k i s,ticket12 A j i k s,ticket23 A j s i k,ticket12 A j i s k,
      ticket23 A k s i j,ticket12 A k i s j,top34 j k s i,top23 j k i s,
      top12 j i k s] at p
  exact p

theorem Plan.pay_ijlr (H : Plan A i j k l r s) :
    4*(ticket A i j l r+ticket A i j r l+ticket A i l r j) ≤ 5*quad A i j l r := by
  have F : Four j l r i := ⟨H.jl,H.jr,H.ij.symm,H.lr,H.il.symm,H.ir.symm⟩
  have z : sources A j l r i=0 := by
    unfold sources; rw [count23 A j l i,count12 A j i l,count23 A j r i,count12 A j i r,count23 A l r i,
      count12 A l i r,H.tijl,H.tijr,H.tilr]
  have p := mixed_cost H.double H.early F H.fjlr z
  unfold quad at p ⊢
  rw [ticket23 A j l i r,ticket12 A j i l r,ticket23 A j r i l,ticket12 A j i r l,
      ticket23 A l r i j,ticket12 A l i r j,top34 j l r i,top23 j l i r,
      top12 j i l r] at p
  exact p

theorem Plan.pay_ijls (H : Plan A i j k l r s) :
    4*(ticket A i j l s+ticket A i j s l+ticket A j l s i) ≤ 5*quad A i j l s := by
  have F : Four i l s j := ⟨H.il,H.is',H.ij,H.ls,H.jl.symm,H.js.symm⟩
  have z : sources A i l s j=0 := by
    unfold sources; rw [count23 A i l j,count23 A i s j,count23 A l s j,count12 A l j s,H.tijl,
      H.tijs,H.tjls]
  have p := mixed_cost H.double H.early F H.fils z
  unfold quad at p ⊢
  rw [ticket23 A i l j s,ticket23 A i s j l,ticket23 A l s j i,ticket12 A l j s i,
      top34 i l s j,top23 i l j s] at p
  exact p

theorem Plan.pay_ijrs (H : Plan A i j k l r s) :
    3*(ticket A i j r s+ticket A i j s r+ticket A i r s j+ticket A j r s i) ≤ 4*quad A i j r s := by
  have F : Four i j r s := ⟨H.ij,H.ir,H.is',H.jr,H.js,H.rs⟩
  have z : sources A i j r s=0 := by
    unfold sources; rw [H.tijs,H.tirs,H.tjrs]
  have p := pure_cost H.double H.early F H.tijr z
  exact p

theorem Plan.pay_iklr (H : Plan A i j k l r s) :
    4*(ticket A i k l r+ticket A i l r k+ticket A k l r i) ≤ 5*quad A i k l r := by
  have F : Four i k r l := ⟨H.ik,H.ir,H.il,H.kr,H.kl,H.lr.symm⟩
  have z : sources A i k r l=0 := by
    unfold sources; rw [count23 A i r l,count23 A k r l,H.tikl,H.tilr,H.tklr]
  have p := mixed_cost H.double H.early F H.fikr z
  unfold quad at p ⊢
  rw [ticket23 A i r l k,ticket23 A k r l i,top34 i k r l] at p
  exact p

theorem Plan.pay_ikls (H : Plan A i j k l r s) :
    4*(ticket A i k l s+ticket A i k s l+ticket A k l s i) ≤ 5*quad A i k l s := by
  have F : Four i l s k := ⟨H.il,H.is',H.ik,H.ls,H.kl.symm,H.ks.symm⟩
  have z : sources A i l s k=0 := by
    unfold sources; rw [count23 A i l k,count23 A i s k,count23 A l s k,count12 A l k s,H.tikl,
      H.tiks,H.tkls]
  have p := mixed_cost H.double H.early F H.fils z
  unfold quad at p ⊢
  rw [ticket23 A i l k s,ticket23 A i s k l,ticket23 A l s k i,ticket12 A l k s i,
      top34 i l s k,top23 i l k s] at p
  exact p

end Ternary.Rail
