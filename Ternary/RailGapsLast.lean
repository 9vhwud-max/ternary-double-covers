import Ternary.RailGapsNext

/-! Four gaps containing the last pair. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {A : List (Box 6)} {i j k l r s : Fin 6}

theorem Plan.need_irs (H : Plan A i j k l r s) :
    2 ≤ ticket A i r s j+ticket A i r s k+ticket A i r s l := by
  have D : Grid i r s j k l :=
    ⟨⟨H.ir,H.is',H.ij,H.rs,H.jr.symm,H.js.symm⟩,
     ⟨H.ir,H.is',H.ik,H.rs,H.kr.symm,H.ks.symm⟩,
     ⟨H.ir,H.is',H.il,H.rs,H.lr.symm,H.ls.symm⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [Xij_symm A r j,Xij_symm A s j,Xij_symm A r k,Xij_symm A s k,Xij_symm A r l,
      Xij_symm A s l,count23 A i r j,count23 A i s j,count23 A r s j,count12 A r j s,
      count23 A i r k,count23 A i s k,count23 A r s k,count12 A r k s,count23 A i r l,
      count23 A i s l,count23 A r s l,count12 A r l s,H.bi,H.bj,
      H.bk,H.bl,H.br,H.pir,H.pis,
      H.pij,H.pjr,H.pjs,H.pik,H.pkr,
      H.pks,H.pil,H.plr,H.pls,H.tirs,
      H.tijr,H.tijs,H.tjrs,H.tikr,H.tiks,
      H.tkrs,H.tilr,H.tils,H.tlrs]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> decide +kernel

theorem Plan.need_jrs (H : Plan A i j k l r s) :
    2 ≤ ticket A j r s i+ticket A j r s k+ticket A j r s l := by
  have D : Grid j r s i k l :=
    ⟨⟨H.jr,H.js,H.ij.symm,H.rs,H.ir.symm,H.is'.symm⟩,
     ⟨H.jr,H.js,H.jk,H.rs,H.kr.symm,H.ks.symm⟩,
     ⟨H.jr,H.js,H.jl,H.rs,H.lr.symm,H.ls.symm⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [Xij_symm A j i,Xij_symm A r i,Xij_symm A s i,Xij_symm A r k,Xij_symm A s k,
      Xij_symm A r l,Xij_symm A s l,count23 A j r i,count12 A j i r,count23 A j s i,
      count12 A j i s,count23 A r s i,count12 A r i s,count23 A j r k,count23 A j s k,
      count23 A r s k,count12 A r k s,count23 A j r l,count23 A j s l,count23 A r s l,
      count12 A r l s,H.bi,H.bj,H.bk,H.bl,
      H.br,H.pjr,H.pjs,H.pij,H.pir,
      H.pis,H.pjk,H.pkr,H.pks,H.pjl,
      H.plr,H.pls,H.tjrs,H.tijr,H.tijs,
      H.tirs,H.tjkr,H.tjks,H.tkrs,H.tjlr,
      H.tjls,H.tlrs]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> decide +kernel

theorem Plan.need_krs (H : Plan A i j k l r s) :
    2 ≤ ticket A k r s i+ticket A k r s j+ticket A k r s l := by
  have D : Grid k r s i j l :=
    ⟨⟨H.kr,H.ks,H.ik.symm,H.rs,H.ir.symm,H.is'.symm⟩,
     ⟨H.kr,H.ks,H.jk.symm,H.rs,H.jr.symm,H.js.symm⟩,
     ⟨H.kr,H.ks,H.kl,H.rs,H.lr.symm,H.ls.symm⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [Xij_symm A k i,Xij_symm A r i,Xij_symm A s i,Xij_symm A k j,Xij_symm A r j,
      Xij_symm A s j,Xij_symm A r l,Xij_symm A s l,count23 A k r i,count12 A k i r,
      count23 A k s i,count12 A k i s,count23 A r s i,count12 A r i s,count23 A k r j,
      count12 A k j r,count23 A k s j,count12 A k j s,count23 A r s j,count12 A r j s,
      count23 A k r l,count23 A k s l,count23 A r s l,count12 A r l s,H.bi,
      H.bj,H.bk,H.bl,H.br,H.pkr,
      H.pks,H.pik,H.pir,H.pis,H.pjk,
      H.pjr,H.pjs,H.pkl,H.plr,H.pls,
      H.tkrs,H.tikr,H.tiks,H.tirs,H.tjkr,
      H.tjks,H.tjrs,H.tklr,H.tkls,H.tlrs]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> decide +kernel

theorem Plan.need_lrs (H : Plan A i j k l r s) :
    2 ≤ ticket A l r s i+ticket A l r s j+ticket A l r s k := by
  have D : Grid l r s i j k :=
    ⟨⟨H.lr,H.ls,H.il.symm,H.rs,H.ir.symm,H.is'.symm⟩,
     ⟨H.lr,H.ls,H.jl.symm,H.rs,H.jr.symm,H.js.symm⟩,
     ⟨H.lr,H.ls,H.kl.symm,H.rs,H.kr.symm,H.ks.symm⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [Xij_symm A l i,Xij_symm A r i,Xij_symm A s i,Xij_symm A l j,Xij_symm A r j,
      Xij_symm A s j,Xij_symm A l k,Xij_symm A r k,Xij_symm A s k,count23 A l r i,
      count12 A l i r,count23 A l s i,count12 A l i s,count23 A r s i,count12 A r i s,
      count23 A l r j,count12 A l j r,count23 A l s j,count12 A l j s,count23 A r s j,
      count12 A r j s,count23 A l r k,count12 A l k r,count23 A l s k,count12 A l k s,
      count23 A r s k,count12 A r k s,H.bi,H.bj,H.bk,
      H.bl,H.br,H.plr,H.pls,H.pil,
      H.pir,H.pis,H.pjl,H.pjr,H.pjs,
      H.pkl,H.pkr,H.pks,H.tlrs,H.tilr,
      H.tils,H.tirs,H.tjlr,H.tjls,H.tjrs,
      H.tklr,H.tkls,H.tkrs]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> decide +kernel

end Ternary.Rail
