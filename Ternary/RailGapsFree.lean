import Ternary.RailPlan

/-! The four missing transversals. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {A : List (Box 6)} {i j k l r s : Fin 6}

theorem Plan.need_iks (H : Plan A i j k l r s) :
    2 ≤ ticket A i k s j+ticket A i k s l+ticket A i k s r := by
  have D : Grid i k s j l r :=
    ⟨⟨H.ik,H.is',H.ij,H.ks,H.jk.symm,H.js.symm⟩,
     ⟨H.ik,H.is',H.il,H.ks,H.kl,H.ls.symm⟩,
     ⟨H.ik,H.is',H.ir,H.ks,H.kr,H.rs.symm⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [Xij_symm A k j,Xij_symm A s j,Xij_symm A s l,Xij_symm A s r,count23 A i k j,
      count23 A i s j,count23 A k s j,count12 A k j s,count23 A i s l,count23 A k s l,
      count23 A i s r,count23 A k s r,H.bi,H.bj,H.bk,
      H.bl,H.br,H.pik,H.pis,H.pks,
      H.pij,H.pjk,H.pjs,H.pil,H.pkl,
      H.pls,H.pir,H.pkr,H.tiks,H.tijk,
      H.tijs,H.tjks,H.tikl,H.tils,H.tkls,
      H.tikr,H.tirs,H.tkrs]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> decide +kernel

theorem Plan.need_ilr (H : Plan A i j k l r s) :
    2 ≤ ticket A i l r j+ticket A i l r k+ticket A i l r s := by
  have D : Grid i l r j k s :=
    ⟨⟨H.il,H.ir,H.ij,H.lr,H.jl.symm,H.jr.symm⟩,
     ⟨H.il,H.ir,H.ik,H.lr,H.kl.symm,H.kr.symm⟩,
     ⟨H.il,H.ir,H.is',H.lr,H.ls,H.rs⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [Xij_symm A l j,Xij_symm A r j,Xij_symm A l k,Xij_symm A r k,count23 A i l j,
      count23 A i r j,count23 A l r j,count12 A l j r,count23 A i l k,count23 A i r k,
      count23 A l r k,count12 A l k r,H.bi,H.bj,H.bk,
      H.bl,H.br,H.pil,H.pir,H.plr,
      H.pij,H.pjl,H.pjr,H.pik,H.pkl,
      H.pkr,H.pis,H.pls,H.tilr,H.tijl,
      H.tijr,H.tjlr,H.tikl,H.tikr,H.tklr,
      H.tils,H.tirs,H.tlrs]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> decide +kernel

theorem Plan.need_jkr (H : Plan A i j k l r s) :
    2 ≤ ticket A j k r i+ticket A j k r l+ticket A j k r s := by
  have D : Grid j k r i l s :=
    ⟨⟨H.jk,H.jr,H.ij.symm,H.kr,H.ik.symm,H.ir.symm⟩,
     ⟨H.jk,H.jr,H.jl,H.kr,H.kl,H.lr.symm⟩,
     ⟨H.jk,H.jr,H.js,H.kr,H.ks,H.rs⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [Xij_symm A j i,Xij_symm A k i,Xij_symm A r i,Xij_symm A r l,count23 A j k i,
      count12 A j i k,count23 A j r i,count12 A j i r,count23 A k r i,count12 A k i r,
      count23 A j r l,count23 A k r l,H.bi,H.bj,H.bk,
      H.bl,H.br,H.pjk,H.pjr,H.pkr,
      H.pij,H.pik,H.pir,H.pjl,H.pkl,
      H.plr,H.pjs,H.pks,H.tjkr,H.tijk,
      H.tijr,H.tikr,H.tjkl,H.tjlr,H.tklr,
      H.tjks,H.tjrs,H.tkrs]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> decide +kernel

theorem Plan.need_jls (H : Plan A i j k l r s) :
    2 ≤ ticket A j l s i+ticket A j l s k+ticket A j l s r := by
  have D : Grid j l s i k r :=
    ⟨⟨H.jl,H.js,H.ij.symm,H.ls,H.il.symm,H.is'.symm⟩,
     ⟨H.jl,H.js,H.jk,H.ls,H.kl.symm,H.ks.symm⟩,
     ⟨H.jl,H.js,H.jr,H.ls,H.lr,H.rs.symm⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [Xij_symm A j i,Xij_symm A l i,Xij_symm A s i,Xij_symm A l k,Xij_symm A s k,
      Xij_symm A s r,count23 A j l i,count12 A j i l,count23 A j s i,count12 A j i s,
      count23 A l s i,count12 A l i s,count23 A j l k,count23 A j s k,count23 A l s k,
      count12 A l k s,count23 A j s r,count23 A l s r,H.bi,H.bj,
      H.bk,H.bl,H.br,H.pjl,H.pjs,
      H.pls,H.pij,H.pil,H.pis,H.pjk,
      H.pkl,H.pks,H.pjr,H.plr,H.tjls,
      H.tijl,H.tijs,H.tils,H.tjkl,H.tjks,
      H.tkls,H.tjlr,H.tjrs,H.tlrs]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> decide +kernel

end Ternary.Rail
