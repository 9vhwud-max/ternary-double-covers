import Ternary.RailGapsFree

/-! Four gaps containing the first pair. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {A : List (Box 6)} {i j k l r s : Fin 6}

theorem Plan.need_ijk (H : Plan A i j k l r s) :
    2 ≤ ticket A i j k l+ticket A i j k r+ticket A i j k s := by
  have D : Grid i j k l r s :=
    ⟨⟨H.ij,H.ik,H.il,H.jk,H.jl,H.kl⟩,
     ⟨H.ij,H.ik,H.ir,H.jk,H.jr,H.kr⟩,
     ⟨H.ij,H.ik,H.is',H.jk,H.js,H.ks⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [H.bi,H.bj,H.bk,H.bl,H.br,
      H.pij,H.pik,H.pjk,H.pil,H.pjl,
      H.pkl,H.pir,H.pjr,H.pkr,H.pis,
      H.pjs,H.pks,H.tijk,H.tijl,H.tikl,
      H.tjkl,H.tijr,H.tikr,H.tjkr,H.tijs,
      H.tiks,H.tjks]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b] <;> decide +kernel

theorem Plan.need_ijl (H : Plan A i j k l r s) :
    2 ≤ ticket A i j l k+ticket A i j l r+ticket A i j l s := by
  have D : Grid i j l k r s :=
    ⟨⟨H.ij,H.il,H.ik,H.jl,H.jk,H.kl.symm⟩,
     ⟨H.ij,H.il,H.ir,H.jl,H.jr,H.lr⟩,
     ⟨H.ij,H.il,H.is',H.jl,H.js,H.ls⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [Xij_symm A l k,count23 A i l k,count23 A j l k,H.bi,H.bj,
      H.bk,H.bl,H.br,H.pij,H.pil,
      H.pjl,H.pik,H.pjk,H.pkl,H.pir,
      H.pjr,H.plr,H.pis,H.pjs,H.pls,
      H.tijl,H.tijk,H.tikl,H.tjkl,H.tijr,
      H.tilr,H.tjlr,H.tijs,H.tils,H.tjls]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b] <;> decide +kernel

theorem Plan.need_ijr (H : Plan A i j k l r s) :
    2 ≤ ticket A i j r k+ticket A i j r l+ticket A i j r s := by
  have D : Grid i j r k l s :=
    ⟨⟨H.ij,H.ir,H.ik,H.jr,H.jk,H.kr.symm⟩,
     ⟨H.ij,H.ir,H.il,H.jr,H.jl,H.lr.symm⟩,
     ⟨H.ij,H.ir,H.is',H.jr,H.js,H.rs⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [Xij_symm A r k,Xij_symm A r l,count23 A i r k,count23 A j r k,count23 A i r l,
      count23 A j r l,H.bi,H.bj,H.bk,H.bl,
      H.br,H.pij,H.pir,H.pjr,H.pik,
      H.pjk,H.pkr,H.pil,H.pjl,H.plr,
      H.pis,H.pjs,H.tijr,H.tijk,H.tikr,
      H.tjkr,H.tijl,H.tilr,H.tjlr,H.tijs,
      H.tirs,H.tjrs]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> decide +kernel

theorem Plan.need_ijs (H : Plan A i j k l r s) :
    2 ≤ ticket A i j s k+ticket A i j s l+ticket A i j s r := by
  have D : Grid i j s k l r :=
    ⟨⟨H.ij,H.is',H.ik,H.js,H.jk,H.ks.symm⟩,
     ⟨H.ij,H.is',H.il,H.js,H.jl,H.ls.symm⟩,
     ⟨H.ij,H.is',H.ir,H.js,H.jr,H.rs.symm⟩,
     fun b => by rw [digits H.toLayout]; unfold width; omega⟩
  apply need H.double H.early H.soft D
  unfold lowCost basis sources
  rw [Xij_symm A s k,Xij_symm A s l,Xij_symm A s r,count23 A i s k,count23 A j s k,
      count23 A i s l,count23 A j s l,count23 A i s r,count23 A j s r,H.bi,
      H.bj,H.bk,H.bl,H.br,H.pij,
      H.pis,H.pjs,H.pik,H.pjk,H.pks,
      H.pil,H.pjl,H.pls,H.pir,H.pjr,
      H.tijs,H.tijk,H.tiks,H.tjks,H.tijl,
      H.tils,H.tjls,H.tijr,H.tirs,H.tjrs]
  rcases H.mode with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> decide +kernel

end Ternary.Rail
