import Ternary.KestrelASix

/-! No domino survives on the three axes, and the two selected planes cannot pay for the third. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

theorem A_only (h : Block L o false s t j) {x : Box 6} (m : x∈L) :
    front s t j x = 0 ∨ front s t j x = 3 := by
  obtain ⟨a,b,c,z⟩ := h.axes
  have n : cube (count L a b c 1) = 0 := by
    have e : count L a b c 1 = fun _ _ _ => 0 := by
      funext u v w
      exact (tight_three h.cov (flipSix z) u v w (A_six h (flipSix z) u v w)).2.1
    rw [e,cube_const]
  have r : total L (fun y => 2^front a b c y * rk a b c 1 y) = 0 :=
    (cube_cell L a b c (rk a b c 1)).symm.trans n
  have t1 := Nat.le_trans (Sora.term m _) (Nat.le_of_eq r)
  rcases A_support h m with u|u|u
  · exact .inl u
  · have eq : rk a b c 1 x=1 := by
      unfold rk; rw [back_eq (flipSix z)]; exact ite_eq_left u
    rw [eq,Nat.mul_one] at t1
    exact False.elim (Nat.not_le_of_gt (Nat.pow_pos (by decide)) t1)
  exact .inr u

theorem A_total (h : Block L o false s t j) :
    total L (fun x => 2^back s t j x * small s t j x) = 162 := by
  obtain ⟨a,b,c,z⟩ := h.axes
  have n : cube (count L a b c 0) = 162 := by
    have e : count L a b c 0 = fun _ _ _ => 6 := by
      funext u v w
      exact (tight_three h.cov (flipSix z) u v w (A_six h (flipSix z) u v w)).1
    rw [e,cube_const]
  refine Eq.trans ?_ ((cube_cell L a b c (rk a b c 0)).symm.trans n)
  apply congrArg (total L); funext x
  simp only [rk,small,back_eq z,back_eq (flipSix z),front]

theorem A_lows (h : Block L o false s t j) (n : u≠o s) :
    cutFee L s u (small s t j) = 15 ∧
    cutFee L s u (fun x => 2^back s t j x * small s t j x) = 54 := by
  obtain ⟨a,b,c,f⟩ := h.fst u n
  have p (x : Box 6) (d : x∈L) : small s t j x = mark (bit x t+bit x j) 0 := by
    have := bits x s; have := bits x t; have := bits x j
    have := A_only h d
    unfold front at this
    unfold small front mark; split <;> split <;> omega
  constructor
  · refine Eq.trans ?_ (A_plane h n).2
    exact Sora.same (fun x d => by rw [p x d])
  have g := f.cost (fun t j a b c => 2^(a+b+c) * mark (t+j) 0)
  refine Eq.trans ?_ g
  unfold cutFee Violet.row
  exact Sora.same (fun x d => by simp only [p x d,back_eq f.sep])

theorem A_37 (h : Block L o false s t j) : 37 ≤ total L (small s t j) := by
  obtain ⟨a,b,c,z⟩ := h.axes
  have n := choose_cost (L:=L) (o:=o) (s:=s) (f:=small s t j)
    (n:=15) (fun _ p => (A_lows h p).1)
  have l := choose_cost (L:=L) (o:=o) (s:=s)
    (f:=fun x => 2^back s t j x * small s t j x) (n:=54) (fun _ p => (A_lows h p).2)
  have p : total L (fun x => 2^back s t j x * small s t j x) +
      8*total L (fun x => chosen o s x * small s t j x) ≤
      8*total L (small s t j) +
      total L (fun x => chosen o s x * (2^back s t j x * small s t j x)) := by
    simp only [← total_scale,← total_plus]
    apply total_le; intro x d
    by_cases r : front s t j x=0
    · have g := r
      unfold front at g
      have := choose_le o s x
      have m : 2^back s t j x ≤ 8 :=
        Nat.pow_le_pow_right (by decide) (back_cap z x)
      have y : chosen o s x = 0 ∨ chosen o s x = 1 := by omega
      rcases y with e|e <;> simp [small,mark,r,e] <;> omega
    simp [small,mark,r]
  have := A_total h
  omega

theorem A_exclude (h : Block L o false s t j) : 81 ≤ L.length := by
  have r : total L (front s t j) + 3 * total L (small s t j) = 3*L.length := by
    rw [← total_scale,← total_plus,← total_const]
    apply Sora.same; intro x d
    rcases A_only h d with e|e <;> simp [small,mark,e]
  have := front_cost h
  have := A_37 h
  omega

end Ternary.Kestrel
