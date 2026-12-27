import Ternary.LyrebirdHead

/-! Lift every earlier signal to a letter of the new direction. -/
namespace Ternary.Lyrebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea DawnDim CometCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def sideview (w : Window d) : Window (d+1) := (some 1,w)

theorem transfer (f : Box (d+1) → Nat) (g : Box d → Nat) (b : Box d) (A : List (Box d))
    (u : ∀ a, f (pad 0 a)=g a) (v : f (pad 1 b)=0) (z : f (pad 2 b)=g b) :
    total (grow b A) f=total (b::A) g := by
  have h : total (A.map (pad 0)) f=total A g := by
    induction A with
    | nil => rfl
    | cons a L ih => rw [List.map_cons,total_cons,total_cons,u,ih]
  unfold grow
  rw [total_cons,total_cons,total_cons,h,z,v,Nat.zero_add]

theorem view_vol (w : Window d) (b : Box d) :
    vol (sideview w) (pad 0 b)=vol w b ∧ vol (sideview w) (pad 1 b)=0 ∧
    vol (sideview w) (pad 2 b)=vol w b := by
  simp [vol,sideview,pad,overlap,Side.hit]

theorem view_axis (v) (b : Box d) (j : Fin d) : axis (pad v b) j.succ=axis b j := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d => rfl

theorem still_hot {b : Box d} {w : Window d} (h : Hot (b::A) j w) :
    Hot (grow b A) j.succ (sideview w) := by
  have e : axis (sideview w) j.succ=axis w j := by
    cases d with
    | zero => exact Fin.elim0 j
    | succ d => rfl
  refine ⟨e.trans h.1,?_,?_⟩
  · unfold Active.count
    refine Eq.trans (transfer _ (oddHit w) b A ?_ ?_ ?_) h.2.1
    · intro a;unfold oddHit;rw [(view_vol w a).1]
    · unfold oddHit;rw [(view_vol w b).2.1]
    unfold oddHit;rw [(view_vol w b).2.2]
  refine Eq.trans (congrArg (fun n => n%2) (transfer _ (toll j w) b A ?_ ?_ ?_)) h.2.2
  · intro a;unfold toll;rw [view_axis,(view_vol w a).1]
  · unfold toll;rw [(view_vol w b).2.1];split <;> rfl
  unfold toll;rw [view_axis,(view_vol w b).2.2]

end Ternary.Lyrebird
