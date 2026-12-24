import Ternary.KestrelPrice

/-! Only one first-shell weak point can remain; every bridge must meet it. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

structure Remains (L : List (Box 6)) (o : I → Letter) (s t j : I) : Prop where
  one : spots L o s t j 1=1
  total : num L o s t j=3
  six : root L o s t j=6
  price : 32*units L o s t j + funds L o s t j + 128 ≤ 64*Ternary.Lower.total L (branch s t j)
  forced : 5 ≤ Ternary.Lower.total L (branch s t j)

theorem narrow (h : Block L o true s t j) (m : L.length≤80) : Remains L o s t j := by
  have r := deficit h m
  obtain ⟨a,b,c⟩ := branch_bound h
  obtain ⟨k,x,y⟩ := stock_zero h
  have y0 := J_cases h
  change Cases _ _ _ _ (root L o s t j) at y0
  unfold num at r
  rcases y0 with ⟨u,v,w,d,e⟩|⟨u,v,w,d,e⟩|⟨u,v,w,d,e⟩|⟨u,v,w,d,e⟩
  · omega
  · omega
  · exact ⟨u,by unfold num; omega,e,by omega,by omega⟩
  omega

theorem first_weak (h : Remains L o s t j) :
    ∃ u v w, deg o s t j u v w=1 ∧ weak L s t j u v w=1 := by
  by_cases y : ∃ u v w, deg o s t j u v w=1 ∧ weak L s t j u v w=1
  · exact y
  have r : spots L o s t j 1=0 := by
    refine Eq.trans (layer_eq (g:=fun _ _ _ => 0) ?_) (layer_const o s t j 1 0)
    intro u v w g
    have n : weak L s t j u v w ≠ 1 := fun k => y ⟨u,v,w,g,k⟩
    unfold weak mark at n ⊢
    split at n
    · exact False.elim (n rfl)
    rename_i m; simp [m]
  have := h.one; omega

theorem branch_pass (h : Block L o true s t j) (d : Remains L o s t j)
    (g : deg o s t j u v w=1) (z : weak L s t j u v w=1) {x : Box 6} (p : x∈L)
    (n : branch s t j x≠0) : ht x s u=1 ∧ ht x t v=1 ∧ ht x j w=1 := by
  have k : cell L s t j u v w (low s t j) = 7 := by
    rw [(J_cell h (show 0 < deg o s t j u v w by omega)).2.1,z]
  have a : cell L s t j u v w (low s t j) =
      total L (fun x => hits o s t j 1 x * low s t j x) := by
    rw [k,← layer_cells,(layer_low h (by decide : 0<1)).1,d.one]
  have f := Sora.flawless (by
    intro y _
    have e := layer_ge o s t j u v w 1 g
      (fun u v w => ht y s u * (ht y t v * ht y j w))
    rw [tri_layer o s t j (ht y s) (ht y t) (ht y j) 1] at e
    simp only [← Nat.mul_assoc] at e ⊢; exact Nat.mul_le_mul_right (low s t j y) e) a p
  have l := (branch_mark h p n).2.1
  rw [branch_box h p n,l] at f
  rcases hit_cases x s u with r|r <;> rcases hit_cases x t v with y|y <;>
    rcases hit_cases x j w with m|m <;> simp [r,y,m] at f ⊢

end Ternary.Kestrel
