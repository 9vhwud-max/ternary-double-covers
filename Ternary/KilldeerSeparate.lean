import Ternary.KilldeerLateral

/-! The two transverse low lists are disjoint even off the parallel minima. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


def Separate (L : List (Box 6)) (s t j : I) (v w : Letter) :=
  ∀ x∈L, live s t j x≠0 → ht x t v+ht x j w≤1

theorem core_change (s t j : I) : core s j t=core s t j := by
  have p : front s j t=front s t j := by funext x; unfold front; omega
  unfold core rk heavy; rw [back_change s t j,p]

theorem outside_twelve (h : Double L) (d : Band L s t j α)
    (f : Slot L true t j s v) (g : Slot L true j s t w)
    (k : weak L t j s v w α=1) : 12≤cutFee L s α (core s t j) := by
  have a := six_through h f.swap ((weak_flip L t j s v w α).symm.trans k)
  have b := six_through h g ((weak_rot L t j s v w α).symm.trans k)
  have y : cutFee L t v (through t s j α)+cutFee L j w (through j s t α) ≤
      cutFee L s α (core s t j) := by
    unfold cutFee through rk
    rw [← total_plus,back_change t j s,← back_rot t j s,← back_rot s t j]
    apply total_le
    intro x p
    by_cases r : back s t j x=0
    · have i : ht x t v=1 → core s t j x=1 := fun m => transverse_all d f p m r
      have o : ht x j w=1 → core s t j x=1 := by
        intro m
        rw [← core_change s t j]
        exact transverse_all (s:=s) (t:=j) (j:=t) (α:=α) (fun u n => (d u n).swap)
          g.swap p m ((congrFun (back_change s t j) x).trans r)
      have n : ht x s α=1 → ht x t v=1 → ht x j w=1 → False := by
        intro a b c
        have := no_corner h f k p b ((congrFun (back_rot s t j) x).symm.trans r)
        omega
      unfold ht at i o n
      rcases hit_cases x s α with a|a <;> rcases hit_cases x t v with b|b <;>
        rcases hit_cases x j w with c|c <;> unfold ht at a b c <;>
        simp [ht,a,b,c,Kestrel.mark,r] at i o n ⊢ <;> omega
    simp [Kestrel.mark,r]
  omega

/-- The two remaining low lists must be disjoint, even on the
unselected first letter. -/
theorem separate (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (g : Slot L true j s t w) (e : Six s t j a b c) :
    Separate L s t j v w := by
  intro x p q
  rcases hit_cases x t v with a|a
  · have := hit_cases x j w; omega
  rcases hit_cases x j w with b|b
  · omega
  obtain ⟨u,n⟩ := side_witness x s
  by_cases o : u=α
  · subst u
    rw [live_rot s t j] at q
    have k := pin_live h f p q a b n
    have := outside_twelve h d f g k
    have := outside_six h m d f g e
    omega
  obtain ⟨r,i,y⟩ := third_letter u α
  have k := pin_live h (d u o) p q n a b
  exact False.elim (no_triple h m d f g o y.symm i e k)

end Ternary.Killdeer
