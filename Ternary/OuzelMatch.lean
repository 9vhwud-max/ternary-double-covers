import Ternary.OuzelSquare

/-! Import both the Latin pattern and its projections into the four-set estimate. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {A : List (Box 6)} {i j k l r s : Fin 6}

theorem Latin.plan (D : Latin A i j k l r s) (B : Seed A) (E : Early A)
    (H : Soft A) : Plan A i j k l r s := by
  have cut' : 0<Xij A j i := by rw [Xij_symm]; exact D.cut
  have left' : 0<Xij A l k := by rw [Xij_symm]; exact D.left
  refine ⟨D.toLayout,B.h,even6 B.h B.t ?_,E,H,?_,
    D.blanks i D.is',D.blanks j D.js,D.blanks k D.ks,
    D.blanks l D.ls,D.blanks r D.rs,
    D.x,B.unique D.cut D.jk.symm,B.unique D.cut D.jl.symm,
    B.unique D.cut D.jr.symm,B.unique D.cut D.js.symm,B.unique cut' D.ik.symm,
    B.unique cut' D.il.symm,B.unique cut' D.ir.symm,B.unique cut' D.is'.symm,
    D.y,B.unique D.left D.lr.symm,B.unique D.left D.ls.symm,
    B.unique left' D.kr.symm,B.unique left' D.ks.symm,
    D.tijk,D.tijl,D.tijr,D.tijs,D.tikl,D.tikr,
    D.tiks,D.tilr,D.tils,D.tirs,D.tjkl,D.tjkr,
    D.tjks,D.tjlr,D.tjls,D.tjrs,D.tklr,D.tkls,
    D.tkrs,D.tlrs,
    five_way B.h E (B.five ⟨D.ik,D.ir,D.kr⟩ (by rw [D.tikr]; decide)),
    five_way B.h E (B.five ⟨D.il,D.is',D.ls⟩ (by rw [D.tils]; decide)),
    five_way B.h E (B.five ⟨D.jk,D.js,D.ks⟩ (by rw [D.tjks]; decide)),
    five_way B.h E (B.five ⟨D.jl,D.jr,D.lr⟩ (by rw [D.tjlr]; decide))⟩
  · rcases D.kind with ⟨a,b,c,_⟩|⟨a,b,c,_⟩
    · exact Or.inl ⟨a,b,c⟩
    · exact Or.inr ⟨a,b,c⟩
  · rcases D.kind with ⟨a,_,_,p,q⟩|⟨a,_,_,p,q⟩
    · exact Or.inl ⟨a,p,q⟩
    · exact Or.inr ⟨a,p,q⟩

theorem Frame.reserve (D : Frame A i j k l r s) (B : Seed A) (E : Early A)
    (H : Soft A) : 26≤C A 4 := by
  rcases D.choose B with q|q
  · exact ((D.latin B q).plan B E H).reserve
  · exact ((D.flip.latin B q).plan B E H).reserve

end Ternary.Ouzel
