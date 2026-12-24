import Ternary.KestrelBridge

/-! Account for each small pair once in the centre and once in shell one. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

def meetZero (o : I → Letter) (s t j : I) (x : Box 6) :=
  spare o s x=1 ∧ spare o t x=1 ∧ spare o j x=1

theorem branch_mid (h : Block L o true s t j) {x : Box 6} (p : x∈L)
    (n : branch s t j x≠0) : meetZero o s t j x := by
  obtain ⟨_,l,f,_⟩ := branch_mark h p n
  rcases bitTwo x s with r|r
  · rw [low_rot s t j] at l
    rcases bitTwo x t with b|b
    · rw [low_rot t j s] at l
      have a : bit x j=1 := by unfold front at f; omega
      obtain ⟨u,v,w⟩ := bridge h.rot.rot p l a
      exact ⟨v,w,u⟩
    obtain ⟨u,v,w⟩ := bridge h.rot p l b
    exact ⟨w,u,v⟩
  exact bridge h p l r

theorem branch_box (h : Block L o true s t j) {x : Box 6} (p : x∈L)
    (n : branch s t j x≠0) : hits o s t j 1 x=1 := by
  obtain ⟨u,v,w⟩ := branch_mid h p n
  have d := choose_split o s x; have e := choose_split o t x; have l := choose_split o j x
  have a : chosen o s x=bit x s := by omega
  have b : chosen o t x=bit x t := by omega
  have c : chosen o j x=bit x j := by omega
  have f := (branch_mark h p n).2.2.1
  unfold front at f
  rw [hits,u,v,w,a,b,c]
  simp [tri,along,mark]; omega

theorem total_mid (h : Block L o true s t j) (f : Weight) :
    atZero L o s t j (fun x => f x * branch s t j x) =
    total L (fun x => f x * branch s t j x) := by
  apply Sora.same; intro x p
  by_cases e : branch s t j x=0
  · simp [e]
  obtain ⟨a,b,c⟩ := branch_mid h p e
  unfold spare at a b c; simp [a,b,c]

theorem total_level (h : Block L o true s t j) (f : Weight) :
    layer o s t j 1 (cells L s t j (fun x => f x * branch s t j x)) =
    total L (fun x => f x * branch s t j x) := by
  rw [layer_cells]; apply Sora.same; intro x p
  by_cases e : branch s t j x=0
  · simp [e]
  simp [branch_box h p e]

theorem branch_bound (h : Block L o true s t j) :
    total L (branch s t j) ≤ 7*spots L o s t j 1 ∧
    total L (branch s t j) ≤ units L o s t j ∧
    2*total L (branch s t j) ≤ funds L o s t j := by
  have e := total_mid h (fun _ => 1)
  have d := total_level h (fun _ => 1)
  simp only [Nat.one_mul] at e d
  have l (x) (p : x∈L) : branch s t j x ≤ low s t j x ∧
      2 * branch s t j x ≤ lvol s t j x := by
    by_cases b : branch s t j x=0
    · simp [b]
    obtain ⟨m,k,_,w⟩ := branch_mark h p b
    rcases w with r|r <;> simp [m,k,lvol,r]
  refine ⟨?_,?_,?_⟩
  · rw [← d,← (layer_low h (show 0<1 by decide)).1,layer_cells,layer_cells]
    apply total_le; intro x p
    exact Nat.mul_le_mul_left _ (l x p).1
  · rw [← e]; exact cell_le (fun x p _ _ _ => (l x p).1)
  rw [← e]; unfold atZero funds
  rw [← cell_scale]
  exact cell_le (fun x p _ _ _ => (l x p).2)

end Ternary.Kestrel
