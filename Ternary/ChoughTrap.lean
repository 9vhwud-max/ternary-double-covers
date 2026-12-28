import Ternary.ChoughCentre

/-! Saturation of the two transverse accounts. -/
namespace Ternary.Chough
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}

/-- The odd right hand side 141 and the shared all-pair count
turn a three-unit allowance on the two partners into two units. -/
theorem squeeze {S T J R n f g : Nat}
    (low : 378 ≤ R) (two : 249 ≤ T+J) (y : n+12≤f)
    (s : 141≤S+n+2*g) (t : 141≤T+2*g) (j : 141≤J+2*g)
    (u : S+T+J+R+f+4*g≤797) :
    g=8 ∧ T=125 ∧ J=125 ∧ S+n=125 ∧ R=378 ∧ f=n+12 ∧
      S+T+J+R+f+4*g=797 := by
  have lower : 8≤g := by omega
  have upper : g≤8 := by omega
  omega

theorem pop_floor (h : Double L) (m : L.length=78) (n : 2≤many L s)
    (z : Six s t j a b c) : 249≤depth L t+depth L j := by
  have p := mark_five h (by omega)
  rw [z.sum] at p
  have := count_cost h t
  have := count_cost h j
  omega

structure Locked (L : List (Box 6)) (s t j : I) : Prop where
  point : C L 0=0
  lines : C L 1=3
  edges : C L 2=11
  four : C L 4 + 355 = 3*depth L s
  five : C L 5 + depth L s = 137
  six : C L 6=8
  own : depth L s+nGap L s 5=125
  first : depth L t=125
  second : depth L j=125

theorem lock (h : Double L) (m : L.length=78) (n : 2≤many L s)
    (f : Frame L s u t j a b c) (r : Ready L t) : Locked L s t j := by
  obtain ⟨d,e⟩ := side_pair h n f r
  have l := (side_pair h n f.ab (partner h m n f r)).2
  obtain ⟨ha,hb,hc⟩ := f.hinge h r
  have z := widths f.sep L
  have o := axis_price h s; have p := axis_price h t; have q := axis_price h j
  rw [e] at p; rw [l] at q
  have y : nGap L s 5 +12≤ C L 5 := by have := split_five f.sep L; omega
  have cost : depth L s+depth L t+depth L j+
      (depth L a+depth L b+depth L c)+C L 5+4*C L 6≤797 := by
    have := (limit h).1
    unfold account at this; omega
  have rear : 378≤depth L a+depth L b+depth L c := by
    have := quiet_depth h ha; have := quiet_depth h hb; have := quiet_depth h hc; omega
  obtain ⟨g,t₀,j₀,S,R,P,E⟩ := squeeze rear (pop_floor h m n f.sep) y o
    (by simpa using p) (by simpa using q) cost
  obtain ⟨A,B,D⟩ := (limit h).2 (by unfold account; omega)
  refine ⟨A,B,D,?_,by omega,g,S,t₀,j₀⟩
  have := size6 L; have := vol6 h; omega

end Ternary.Chough
