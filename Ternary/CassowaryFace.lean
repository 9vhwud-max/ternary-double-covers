import Ternary.CassowaryLists

/-! Reconstruction of the depth, ties and high-mass score. -/
namespace Ternary.Cassowary
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Auk Eider Blackcap
variable {F : Map3} {T : Family}

theorem represents.area (h : represents F T) (c a b : Ink)
    (ac : a≠c) (bc : b≠c) (ab : a≠b) :
    Auk.area (pageZ F c)=2*((T a).length+(T b).length) := by
  have e := h.parity c a b ac bc ab
  rw [h.page c a b ac bc ab,e.frame.even,e.mass]

theorem represents.volume (h : represents F T) : volume3 F=4*size T := by
  rw [volume3,sum3,h.area 0 1 2 (by decide) (by decide) (by decide),
    h.area 1 2 0 (by decide) (by decide) (by decide),
    h.area 2 0 1 (by decide) (by decide) (by decide)]
  simp only [size,sum3]
  omega

theorem represents.edge (h : represents F T) (c a b : Ink)
    (ac : a≠c) (bc : b≠c) (ab : a≠b) :
    shade2 (depth F)=shade2 (sheet (T a)) := by
  funext x y
  have := h c a b ac bc ab x y
  have := h a b c (Ne.symm ab) (Ne.symm ac) bc x y
  have := h b c a (Ne.symm bc) ab (Ne.symm ac) x y
  unfold shade2 depth
  rw [shuffled _ ac bc ab]; omega

theorem represents.tie (h : represents F T) (c : Ink) :
    balance F c=Blackcap.tie (sheet (T (c+1))) (sheet (T (c+2))) := by
  obtain ⟨u,v,w⟩ := Xantus.turn c
  funext x y
  have := h (c+1) c (c+2) u (Ne.symm w) v x y
  have := h (c+2) c (c+1) v w u x y
  unfold balance Blackcap.tie bit
  split <;> split <;> omega

theorem represents.floor (h : represents F T) (c : Ink) :
    Blackcap.bill (T (c+1)) (T (c+2))≤Auk.area (pageZ (rate F) c) := by
  obtain ⟨u,v,w⟩ := Xantus.turn c
  have ab := h.parity _ _ _ (Ne.symm u) (Ne.symm v) w
  have ht := improve (pageZ F c) (depth F) (balance F c)
  rw [h.edge _ _ _ (Ne.symm u) (Ne.symm v) w,h.tie c,h.page _ _ _ (Ne.symm u) (Ne.symm v) w,
    ab.mass] at ht
  change Blackcap.bill _ _ ≤ Auk.area (exactDebit (pageZ F c) (depth F) (balance F c))
  rw [h.page _ _ _ (Ne.symm u) (Ne.symm v) w,h.tie c]
  exact ht

theorem represents.high (h : represents F T) (m : 9≤size T) :
    27*base+19*volume3 F ≤ face F := by
  have ab := h.parity 2 0 1 (by decide) (by decide) (by decide)
  have bc := h.parity 0 1 2 (by decide) (by decide) (by decide)
  have ht := Blackcap.high ab bc m
  have f : Blackcap.bill (T 1) (T 2)≤Auk.area (pageZ (rate F) 0) := h.floor 0
  have g : Blackcap.bill (T 2) (T 0)≤Auk.area (pageZ (rate F) 1) := h.floor 1
  have j : Blackcap.bill (T 0) (T 1)≤Auk.area (pageZ (rate F) 2) := h.floor 2
  rw [h.volume,face,volume3,sum3]
  simp only [size,sum3]; omega

end Ternary.Cassowary
