import Ternary.GuillemotSaving

/-! A doubled axis protects the three rear columns in rank five. -/
namespace Ternary.Guillemot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem front_rules (d : Band L s t j α) (f : Band L t j s β)
    {x : Box 6} (p : x∈L) (k : 2≤front s t j x) :
    back s t j x=3 ∨ (back s t j x=0 ∧ front s t j x=3)
      ∨ 3<back s t j x := by
  have a : bit x s=1 →
      (back s t j x=0 → bit x t=1 ∧ bit x j=1) ∧
      (back s t j x=1 ∨ back s t j x=2 → bit x t=0 ∧ bit x j=0) := by
    intro bs
    obtain ⟨u,l,g⟩ := band_hits x bs α
    exact J_shape (d u l) p g
  have b : bit x t=1 →
      (back s t j x=0 → bit x j=1 ∧ bit x s=1) ∧
      (back s t j x=1 ∨ back s t j x=2 → bit x j=0 ∧ bit x s=0) := by
    intro bt
    obtain ⟨v,l,g⟩ := band_hits x bt β
    rw [back_rot s t j]
    exact J_shape (f v l) p g
  have := Kestrel.bits x s; have := Kestrel.bits x t; have := Kestrel.bits x j
  unfold front at k ⊢
  omega

theorem mated (d : Band L s t j α) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) (k : pairs x=5) :
    bit x a=1 ∧ bit x b=1 ∧ bit x c=1 := by
  have z := back_eq e x
  have y := e.mass x
  have := Kestrel.bits x s; have := Kestrel.bits x t; have := Kestrel.bits x j
  have := Kestrel.bits x a; have := Kestrel.bits x b; have := Kestrel.bits x c
  by_cases l : bit x s=1
  · obtain ⟨u,r,i⟩ := band_hits x l α
    have w := (J_shape (d u r) p i).2
    omega
  omega

theorem raised (h : Double L) (d : Band L s t j α) (e : Six s t j a b c) :
    423≤depth L a+depth L b+depth L c+6*C L 6 := by
  have x := Chickadee.no_gap (L:=L) (i:=a) (fun _ p k => (mated d e p k).1)
  have y := Chickadee.no_gap (L:=L) (i:=b) (fun _ p k => (mated d e p k).2.1)
  have z := Chickadee.no_gap (L:=L) (i:=c) (fun _ p k => (mated d e p k).2.2)
  have := axis_price h a; have := axis_price h b; have := axis_price h c
  omega

end Ternary.Guillemot
