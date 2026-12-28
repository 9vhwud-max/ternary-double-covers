import Ternary.ChickadeeFare

/-! An identity retaining every singleton-side surcharge. -/
namespace Ternary.Chickadee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


theorem Aligned.balance (d : Aligned L s t j) (f : Frame L s u a b c t j) :
    2*(depth L a+depth L b+depth L c) + 6*(depth L t+depth L j) +
      6*C L 6 + 12*depth L s + saved L s t j = 3*485 + 30*L.length := by
  have e := cut_full (fun v => fare_plane (d v))
  rw [← e,← total_const L 30]
  simp only [depth_eq,C,saved,← total_scale,← total_plus]
  apply on_list
  intro x p
  obtain ⟨r,y⟩ := d.form p
  have z := J_back f x
  have := Kestrel.bits x t; have := Kestrel.bits x j
  have := Kestrel.bits x a; have := Kestrel.bits x b; have := Kestrel.bits x c
  have w := charge (r:=back s t j x) (q:=bit x t+bit x j) (by omega) (by omega)
    (by intro h; obtain ⟨_,_⟩ := r h; omega)
    (by intro h; obtain ⟨_,_⟩ := y h; omega) (flag_alt x s)
  have k : bit x s+(bit x t+bit x j)+back s t j x=pairs x := by
    rw [z,f.sep.mass]; omega
  rw [k] at w
  unfold changeFee bill
  omega

theorem Aligned.high (d : Aligned L s t j) (f : Frame L s u a b c t j)
    {x : Box 6} (p : x∈L) (k : pairs x=5) :
    bit x a=1 ∧ bit x b=1 ∧ bit x c=1 := by
  have z := J_back f x
  have := f.sep.mass x
  have := Kestrel.bits x a; have := Kestrel.bits x b; have := Kestrel.bits x c
  have := Kestrel.bits x s; have := Kestrel.bits x t; have := Kestrel.bits x j
  have y := (d.form p).2
  omega

end Ternary.Chickadee
