import Ternary.JadeDiagPairs
import Ternary.JadeSlice

/-! A single compressed three-cell cover can be used independently in
every slice. Its price competes with all local replacement certificates. -/
namespace Ternary.JadeDiag
open Lower Chart DawnMix JadeSlice HaloClip
set_option maxHeartbeats 2300000
variable {d : Nat} {A M : List (Box (d+2))} {R : List (Box d)}

def bank (A M : List (Box (d+2))) (i : Fin (d+2)) (c : Nat) (v : I) :=
  (restrictList A i v).length + (restrictList M i v).length - c

theorem transfer (h : Mixed A M) (p : Represents A M R)
    (i : Fin (d+2)) (v : I) (u : I → Cell) {r : Nat}
    (s : Saves (restrictList A i v) (restrictList M i v) r) :
    Saves (restrictList A i v) (restrictList M i v)
      (max r (bank A M i (price A M R u) v)) := by
  by_cases le : bank A M i (price A M R u) v ≤ r
  · rw [Nat.max_eq_left le];exact s
  rw [Nat.max_eq_right (by omega)]
  obtain ⟨m,e⟩ := compressed h p u
  refine ⟨_,_,⟨fun t => (HaloAxis.sliceMixed h i v t).trans (m t).symm,?_⟩⟩
  unfold bank at *
  omega

theorem good (h : Mixed A M) (p : Represents A M R)
    (i : Fin (d+2)) (u : I → I → Cell) {r : I → Nat}
    (s : Good A M i r) :
    Good A M i (fun v => max (r v) (bank A M i (price A M R (u v)) v)) :=
  fun v => transfer h p i v (u v) (s v)

theorem settle (lo : Floor (d+1)) (h : Mixed A M) (p : Represents A M R)
    (i : Fin (d+2)) (u : I → I → Cell) {r : I → Nat}
    (s : Good A M i r)
    (paid : 2^(d+1) ≤ total A (HaloAxis.flag i) + total M (HaloAxis.flag i) +
      sum3 (fun v => max (r v) (bank A M i (price A M R (u v)) v)) + 1) :
    2^(d+2) ≤ A.length + M.length :=
  settled lo h i (good h p i u s) paid

variable {X Y : List (Box (d+3))} {K : List (Box (d+1))}

noncomputable def payout (X Y : List (Box (d+3))) (K : List (Box (d+1)))
    (u : I → Cell) (i : Fin d) (v : I) :=
  max (duos X i v) (bank X Y i.succ.succ.succ (price X Y K u) v)

theorem applyAll (h : Mixed X Y) (p : Represents X Y K) (u : I → Cell) :
    Valid X Y (payout X Y K u) :=
  fun i v => transfer h p i.succ.succ.succ v u (automatic h i v)

theorem oneUnit (lo : Floor (d+2)) (h : Mixed X Y) (big : 10240 ≤ d)
    (p : Represents X Y K) (u : I → Cell)
    (lt : X.length+Y.length < 8*2^d) :
    30*d*(X.length+Y.length)^2 + (87*d+58*savings (payout X Y K u))*2^d ≤
    30*d*(overlapMass X Y+1) :=
  JadeSlice.oneUnit lo h big (applyAll h p u) lt

end Ternary.JadeDiag
