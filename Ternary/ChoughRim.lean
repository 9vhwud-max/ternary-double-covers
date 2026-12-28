import Ternary.ChoughQuota

/-! Two tests common to the centre and the side label. -/
namespace Ternary.Chough
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}

/-- A or C in the frame of a minimum plane. -/
def Rim : Tint → Prop
  | .main _ => False
  | _ => True

def shown (s t : I) (k : Nat) (x : Box 6) :=
  if bit x t=1 ∧ pairs x-bit x s=k then 1 else 0
def barred (s t : I) (x : Box 6) :=
  if bit x t=0 ∧ 3≤pairs x-bit x s then 1 else 0

theorem surface (z : Six s t j a b c) (x : Box 6) :
    pairs x-bit x s=bit x t+bit x j+bit x a+bit x b+bit x c := by
  have := z.mass x; omega

theorem rim_test {p : Tint} (r : Place L s u t p) (k : Rim p) :
    cutFee L s u (barred s t)=0 ∧ cutFee L s u (shown s t 4)=12 := by
  cases r with
  | main f => contradiction
  | side f =>
    simp only [cutFee,barred,shown,surface f.sep]
    exact ⟨f.cost (fun t j a b c => if t=0 ∧ 3≤t+j+a+b+c then 1 else 0),
      f.cost (fun t j a b c => if t=1 ∧ t+j+a+b+c=4 then 1 else 0)⟩
  | hub f =>
    simp only [cutFee,barred,shown,surface f.sep]
    exact ⟨f.cost (fun a b t i j => if t=0 ∧ 3≤a+b+t+i+j then 1 else 0),
      f.cost (fun a b t i j => if t=1 ∧ a+b+t+i+j=4 then 1 else 0)⟩

theorem selected_hit (n : 2≤many L s) (x : Box 6) (e : bit x s=1) :
    ∃ v, Violet.Minimum L s v ∧ ht x s v=1 := by
  obtain ⟨v,w,d,k,l⟩ := twice_iff.mpr n
  have y : ht x s v=1 ∨ ht x s w=1 := by
    have q := hit_sum x s
    unfold sum3 at q
    have a := hit_cases x s 0; have b := hit_cases x s 1; have c := hit_cases x s 2
    rcases three_letters v with rfl|rfl|rfl <;> rcases three_letters w with rfl|rfl|rfl <;>
      first | contradiction | omega
  exact y.elim (fun f => ⟨v,k,f⟩) (fun f => ⟨w,l,f⟩)

end Ternary.Chough
