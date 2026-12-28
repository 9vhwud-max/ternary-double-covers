import Ternary.ChoughTrap

/-! Two minimum sections cap the rank-four degree. -/
namespace Ternary.Chough
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}

/-- Any two minimum sections cap the next parent layer, independently
of whether their labelled directions agree. -/
theorem project (g : Frame L s u t j a b c) (k : Nat) :
    C (restrictList L s u) k =
      Violet.seven (fun x y z l r => if x+y+z+l+r=k then 1 else 0) := by
  unfold C
  rw [restrict_total]
  refine Eq.trans ?_ (g.cost (fun x y z l r => if x+y+z+l+r=k then 1 else 0))
  unfold Violet.row
  apply congrArg (total L); funext x
  have : pairs (shrink x s) = bit x t+bit x j+bit x a+bit x b+bit x c := by
    have p : pairs x=pairs (shrink x s)+bit x s := pairs_shrink x s
    have := g.sep.mass x; omega
  rw [this]

theorem listed (h : Double L) (r : Violet.Minimum L s u) :
    C (restrictList L s u) 0=0 ∧ C (restrictList L s u) 1=3 ∧
    C (restrictList L s u) 3=4 := by
  obtain ⟨_,_,_,_,_,g⟩ := frame_of_minimum h r
  exact ⟨project g 0,project g 1,project g 3⟩

theorem two_cap (_h : Double L) (n : 2≤many L s) (k : Nat) (a : Nat)
    (y : ∀ v, Violet.Minimum L s v → C (restrictList L s v) k=a) :
    nPair L s (k+1)≤2*a := by
  obtain ⟨v,w,d,p,q⟩ := twice_iff.mpr n
  have z : nPair L s (k+1)≤C (restrictList L s v) k+C (restrictList L s w) k := by
    rw [letter_total,letter_total,← total_plus]
    apply total_le
    intro x i
    by_cases b : bar s (k+1) x=0
    · rw [b]; omega
    have e : bit x s=1 := by unfold bar at b; split at b <;> grind
    have y := hit_sum x s
    have a := hit_cases x s 0; have j := hit_cases x s 1; have l := hit_cases x s 2
    have ge : 1≤ht x s v+ht x s w := by
      unfold sum3 at y
      rcases three_letters v with rfl|rfl|rfl <;> rcases three_letters w with rfl|rfl|rfl <;>
        first | contradiction | omega
    rw [← Nat.add_mul]
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ ge)
  rw [y v p,y w q] at z
  omega

theorem double_caps (h : Double L) (n : 2≤many L s) :
    nPair L s 1=0 ∧ nPair L s 4≤8 ∧ (depth L s=123 → nPair L s 4≤6) := by
  have b := two_cap h n 0 0 (fun _ p => (listed h p).1)
  have f := two_cap h n 3 4 (fun _ p => (listed h p).2.2)
  refine ⟨Nat.eq_zero_of_le_zero b,f,?_⟩
  intro z
  have r := (depth_min h s).2.mp z
  have u := transfer L s 3
  rw [show (3:Nat)+1=4 from rfl] at u
  unfold faceSum at u
  rw [(listed h (r 0)).2.2,(listed h (r 1)).2.2,(listed h (r 2)).2.2] at u
  omega

end Ternary.Chough
