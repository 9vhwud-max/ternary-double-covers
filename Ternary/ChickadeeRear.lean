import Ternary.ChickadeeBalance

/-! The three rear directions retain their full rank-five price. -/
namespace Ternary.Chickadee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


theorem no_gap (all : ∀ x, x∈L → pairs x=5 → bit x i=1) :
    nGap L i 5 = 0 := by
  have y : nGap L i 5 = total L (fun _ => 0) := by
    apply on_list
    intro x p; unfold gap; split
    · rename_i d
      have := all x p d.1; omega
    rfl
  rw [y,total_const,Nat.zero_mul]

theorem back_floor (h : Double L) (d : Aligned L s t j)
    (f : Frame L s u a b c t j) :
    423≤depth L a+depth L b+depth L c+6*C L 6 := by
  have e := no_gap (L:=L) (i:=a) (fun _ p k => (d.high f p k).1)
  have y := no_gap (L:=L) (i:=b) (fun _ p k => (d.high f p k).2.1)
  have z := no_gap (L:=L) (i:=c) (fun _ p k => (d.high f p k).2.2)
  have := axis_price h a; have := axis_price h b; have := axis_price h c
  omega

theorem ordinary_rows (h : Double L) (m : L.length=78)
    (d : Aligned L s t j) (f : Frame L s u a b c t j) :
    378 ≤ depth L a + depth L b + depth L c ∧ 250 ≤ depth L t + depth L j := by
  have e := (parallel_width h d.all).2
  have v := mark_five h (by omega)
  rw [f.sep.sum] at v
  have := count_cost h t; have := count_cost h j
  refine ⟨?_,by omega⟩
  obtain ⟨sa,sb,sc,_,_,_,_,at',aj,_,bt,bj,ct,cj,_,_⟩ := f.sep
  have x {k : I} (z : s≠k) (p : Ready L k) := orientation h m (by omega) f z p
  have r := quiet_depth h (t:=a) (fun p => (x sa p).elim at' aj)
  have l := quiet_depth h (t:=b) (fun p => (x sb p).elim bt bj)
  have g := quiet_depth h (t:=c) (fun p => (x sc p).elim ct cj)
  omega

end Ternary.Chickadee
