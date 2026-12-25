import Ternary.RailGapsFirst

/-! Four gaps containing the second pair. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {A : List (Box 6)} {i j k l r s : Fin 6}

theorem Plan.need_ikl (H : Plan A i j k l r s) :
    2 ≤ ticket A i k l j+ticket A i k l r+ticket A i k l s := by
  have D : Grid i k l j r s :=
    ⟨⟨H.ik,H.il,H.ij,H.kl,H.jk.symm,H.jl.symm⟩,
     ⟨H.ik,H.il,H.ir,H.kl,H.kr,H.lr⟩,
     ⟨H.ik,H.il,H.is',H.kl,H.ks,H.ls⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [Xij_symm A k j,Xij_symm A l j,count23 A i k j,count23 A i l j,count23 A k l j,
      count12 A k j l,H.bi,H.bj,H.bk,H.bl,
      H.br,H.pik,H.pil,H.pkl,H.pij,
      H.pjk,H.pjl,H.pir,H.pkr,H.plr,
      H.pis,H.pks,H.pls,H.tikl,H.tijk,
      H.tijl,H.tjkl,H.tikr,H.tilr,H.tklr,
      H.tiks,H.tils,H.tkls]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b] <;> decide +kernel

theorem Plan.need_jkl (H : Plan A i j k l r s) :
    2 ≤ ticket A j k l i+ticket A j k l r+ticket A j k l s := by
  have D : Grid j k l i r s :=
    ⟨⟨H.jk,H.jl,H.ij.symm,H.kl,H.ik.symm,H.il.symm⟩,
     ⟨H.jk,H.jl,H.jr,H.kl,H.kr,H.lr⟩,
     ⟨H.jk,H.jl,H.js,H.kl,H.ks,H.ls⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [Xij_symm A j i,Xij_symm A k i,Xij_symm A l i,count23 A j k i,count12 A j i k,
      count23 A j l i,count12 A j i l,count23 A k l i,count12 A k i l,H.bi,
      H.bj,H.bk,H.bl,H.br,H.pjk,
      H.pjl,H.pkl,H.pij,H.pik,H.pil,
      H.pjr,H.pkr,H.plr,H.pjs,H.pks,
      H.pls,H.tjkl,H.tijk,H.tijl,H.tikl,
      H.tjkr,H.tjlr,H.tklr,H.tjks,H.tjls,
      H.tkls]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b] <;> decide +kernel

theorem Plan.need_klr (H : Plan A i j k l r s) :
    2 ≤ ticket A k l r i+ticket A k l r j+ticket A k l r s := by
  have D : Grid k l r i j s :=
    ⟨⟨H.kl,H.kr,H.ik.symm,H.lr,H.il.symm,H.ir.symm⟩,
     ⟨H.kl,H.kr,H.jk.symm,H.lr,H.jl.symm,H.jr.symm⟩,
     ⟨H.kl,H.kr,H.ks,H.lr,H.ls,H.rs⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [Xij_symm A k i,Xij_symm A l i,Xij_symm A r i,Xij_symm A k j,Xij_symm A l j,
      Xij_symm A r j,count23 A k l i,count12 A k i l,count23 A k r i,count12 A k i r,
      count23 A l r i,count12 A l i r,count23 A k l j,count12 A k j l,count23 A k r j,
      count12 A k j r,count23 A l r j,count12 A l j r,H.bi,H.bj,
      H.bk,H.bl,H.br,H.pkl,H.pkr,
      H.plr,H.pik,H.pil,H.pir,H.pjk,
      H.pjl,H.pjr,H.pks,H.pls,H.tklr,
      H.tikl,H.tikr,H.tilr,H.tjkl,H.tjkr,
      H.tjlr,H.tkls,H.tkrs,H.tlrs]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> decide +kernel

theorem Plan.need_kls (H : Plan A i j k l r s) :
    2 ≤ ticket A k l s i+ticket A k l s j+ticket A k l s r := by
  have D : Grid k l s i j r :=
    ⟨⟨H.kl,H.ks,H.ik.symm,H.ls,H.il.symm,H.is'.symm⟩,
     ⟨H.kl,H.ks,H.jk.symm,H.ls,H.jl.symm,H.js.symm⟩,
     ⟨H.kl,H.ks,H.kr,H.ls,H.lr,H.rs.symm⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [Xij_symm A k i,Xij_symm A l i,Xij_symm A s i,Xij_symm A k j,Xij_symm A l j,
      Xij_symm A s j,Xij_symm A s r,count23 A k l i,count12 A k i l,count23 A k s i,
      count12 A k i s,count23 A l s i,count12 A l i s,count23 A k l j,count12 A k j l,
      count23 A k s j,count12 A k j s,count23 A l s j,count12 A l j s,count23 A k s r,
      count23 A l s r,H.bi,H.bj,H.bk,H.bl,
      H.br,H.pkl,H.pks,H.pls,H.pik,
      H.pil,H.pis,H.pjk,H.pjl,H.pjs,
      H.pkr,H.plr,H.tkls,H.tikl,H.tiks,
      H.tils,H.tjkl,H.tjks,H.tjls,H.tklr,
      H.tkrs,H.tlrs]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> decide +kernel

end Ternary.Rail
