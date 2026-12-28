import Ternary.ChoughRear

/-! Do not pay twice for rank-two boxes seen by both partners. -/
namespace Ternary.Chough
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}

theorem sync_flags (h : Double L) (n : 2≤many L s)
    (f : Frame L s u t j a b c) (r : Ready L t)
    (x : Box 6) (i : x ∈ L) (e : bit x s=1) : bit x t=bit x j := by
  obtain ⟨v,l⟩ := r
  obtain ⟨w,m,d⟩ := selected_hit n x e
  have y := Violet.reverse h l f.sep.1.symm (f.side h)
  have q := Violet.reverse h m f.sep.1 (y.link h)
  cases q with
  | side p => exact A_flags (show Slot L false s t j w from ⟨_,_,_,p⟩) i d

theorem outside (h : Double L) (n : 2≤many L s)
    (f : Frame L s u t j a b c) (rt : Ready L t) (rj : Ready L j) :
    nGap L s 1+nGap L s 4+nGap L s 5+
      (nPair L s 2+nPair L t 2+nPair L j 2+12+12) ≤ short L s+C L 2 := by
  have y : nGap L s 1+nGap L s 4+nGap L s 5+
      (nPair L s 2+nPair L t 2+nPair L j 2+
        total L (rearPair s t j)+total L (rearPair s j t)) ≤ short L s+C L 2 := by
    simp only [nGap,nPair,Violet.short,C,← total_plus]
    apply total_le; intro x i
    exact local_fee x s t j (sync_flags h n f rt x i) (by have := f.sep.mass x; omega)
  obtain ⟨v,l⟩ := rt
  obtain ⟨w,d⟩ := rj
  have g : Slot L false s t j u := ⟨a,b,c,f⟩
  have := reserve (g.across h l)
  have := reserve (g.swap.across h d)
  omega

theorem shortfall {S A B N F : Nat}
    (lo : 123≤S) (wide : S+N=156) (paid : S+F=125)
    (target : A+355=3*S) (small : B≤8) (strict : S=123 → B≤6)
    (e : 3+A+F+33 ≤ N+11+B) : False := by
  by_cases r : S=123
  · have := strict r; omega
  omega

end Ternary.Chough
