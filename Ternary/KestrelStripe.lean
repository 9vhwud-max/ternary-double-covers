import Ternary.KestrelMargins

/-! Integer continuation from the 26 pinned or nonweak cells to the last point. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

def stripe (s t j a : I) (i : Letter) : Weight :=
  fun x => ht x a i * core s t j x
theorem layer_stripe (h : Block L o true s t j) (z : Six s t j a b c)
    (i : Letter) {k : Nat} (n : 0<k) :
    layer o s t j k (cells L s t j (stripe s t j a i)) + 2*spots L o s t j k =
      2*tri 1 2 1 2 1 2 k := by
  unfold spots
  rw [← layer_mul,← layer_add,← layer_const]
  apply layer_eq; intro u v w g
  exact slice_core h (u:=u) (v:=v) (w:=w) (g.symm ▸ n) z i

theorem stripe_eight (L : List (Box 6)) (s t j a : I) (i : Letter) :
    cube (cells L s t j (stripe s t j a i))=8*total L (stripe s t j a i) := by
  unfold cells
  rw [cube_cell,← total_scale]
  apply congrArg (total L); funext x
  by_cases n : core s t j x = 0
  · simp [stripe,n]
  rw [(core_flag x n).1]

/-- The 23 nonweak cells account for 46. The missing contribution must
complete a multiple of eight; between zero and six only two works. -/
theorem centre_stripe (h : Block L o true s t j) (r : Remains L o s t j)
    (z : Six s t j a b c) (i : Letter) :
    atZero L o s t j (stripe s t j a i) = 2 := by
  have d := layer_stripe h z i (show 0<1 by decide)
  have e := layer_stripe h z i (show 0<2 by decide)
  have f := layer_stripe h z i (show 0<3 by decide)
  change _ + 2*_ = 12 at d
  change _ + 2*_ = 24 at e
  change _ + 2*_ = 16 at f
  have n := layer_sum o s t j (cells L s t j (stripe s t j a i))
  rw [stripe_eight] at n
  change 8*_ = atZero L o s t j (stripe s t j a i) + _ + _ + _ at n
  have g : atZero L o s t j (stripe s t j a i) ≤ root L o s t j :=
    slice_le L s t j (o s) (o t) (o j) a i
  have y := r.total
  unfold num at y
  have := r.six
  omega

theorem pin_two (h : Block L o true s t j) (n : deg o s t j u v w=1)
    (w1 : weak L s t j u v w=1) (z : Six s t j a b c)
    (r : Correct L s t j u v w a) (i : Letter) :
    slotSum L s t j u v w a i (rk s t j 1)=2 := by
  have y : 0 < deg o s t j u v w := by omega
  have d := slice_two h y z r i
  have p := (J_cell h y).2.2.2.2
  have f := slice_le (f:=rk s t j 0) L s t j u v w a i
  have q : slotSum L s t j u v w a i (edge01 s t j) =
      slotSum L s t j u v w a i (rk s t j 0) + slotSum L s t j u v w a i (rk s t j 1) := by
    simp only [slotSum,edge01,Nat.mul_add,cell_add]
  unfold count at p
  rw [q] at d; omega

end Ternary.Kestrel
