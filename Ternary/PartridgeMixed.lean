import Ternary.PartridgeRow

/-! Sum over all nine pairs of a front and a rear axis. -/
namespace Ternary.Partridge
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem mix_box (D : Nest) (x : Box 6) :
    (1+bit x D.s)*restPrice D.s D.t D.j x+
    (1+bit x D.t)*restPrice D.t D.j D.s x+
    (1+bit x D.j)*restPrice D.j D.s D.t x =
    mix (D.q x) (D.r x) := by
  have a : back D.t D.j D.s x = D.r x := D.rot x
  have b : back D.j D.s D.t x = D.r x := (D.next.rot x).trans (D.rot x)
  have g : pairs x = D.q x + D.r x := (D.mass x).symm
  unfold restPrice outsideRank
  rw [a,b,show back D.s D.t D.j x=D.r x from rfl,g]
  have l : ∀ (s t j : Fin 2) (r : Fin 4),
      (1+s.val)*rearPL (s.val+t.val+j.val+r.val-s.val) r.val+
      (1+t.val)*rearPL (s.val+t.val+j.val+r.val-t.val) r.val+
      (1+j.val)*rearPL (s.val+t.val+j.val+r.val-j.val) r.val =
        mix (s.val+t.val+j.val) r.val := by decide +kernel
  have k (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  exact l ⟨_,k D.s⟩ ⟨_,k D.t⟩ ⟨_,k D.j⟩ ⟨_,(D.ranges x).2.1⟩

theorem mixed510 (D : Nest) :
    510≤total D.L (fun x => mix (D.q x) (D.r x)) := by
  have p := Nat.add_le_add (Nat.add_le_add (one170 D) (one170 D.next))
    (one170 D.next.next)
  apply Nat.le_trans p; apply Nat.le_of_eq
  unfold rowPay
  change total D.L _ + total D.L _ + total D.L _ = _
  rw [← total_plus,← total_plus]
  exact Sora.same (fun x _ => mix_box D x)

end Ternary.Partridge
