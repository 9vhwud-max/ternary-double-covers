import Ternary.KestrelSum

/-! The eight common corners see a total of at most sixteen hits. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

theorem all_axes {d : Nat} (x : Box d) (y : Point d)
    (p : ∀ i, (axis x i).hit (axis y i) = 1) : hit x y = 1 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [hit,ih x.2 y.2 (fun i => p i.succ),Nat.mul_one]; exact p 0

theorem point_cap (h : Double L) (d : Six s t j a b c) (u v w i k l : Letter) :
    cell L s t j u v w (fun x => ht x a i * (ht x b k * ht x c l)) ≤ 2 := by
  obtain ⟨st,sj,sa,sb,sc,tj,ta,tb,tc,ja,jb,jc,ab,ac,bc,all⟩ := d
  let y (m : I) := if m=s then u else if m=t then v else if m=j then w
    else if m=a then i else if m=b then k else l
  have r : total L (fun x => hit x (word y)) = 2 := h _
  rw [← r]
  apply total_le; intro x _
  rcases hit_cases x s u with p|p
  · simp [p]
  rcases hit_cases x t v with q|q
  · simp [q]
  rcases hit_cases x j w with z|z
  · simp [z]
  rcases hit_cases x a i with f|f
  · simp [f]
  rcases hit_cases x b k with g|g
  · simp [g]
  rcases hit_cases x c l with e|e
  · simp [e]
  have ok : hit x (word y)=1 := by
    apply all_axes; intro m
    rw [Cedar.get]
    change ht x m (y m) = 1
    rcases all m with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [y,st.symm,sj.symm,sa.symm,sb.symm,sc.symm,tj.symm,ta.symm,tb.symm,
        tc.symm,ja.symm,jb.symm,jc.symm,ab.symm,ac.symm,bc.symm,p,q,z,f,g,e]
  simp [ok,p,q,z,f,g,e]

theorem chosen_cell (L : List (Box 6)) (s t j : I) (u v w : Letter) (o : I → Letter)
    (a : I) (f : Weight) {n : Nat}
    (p : ∀ i, i ≠ o a → cell L s t j u v w (fun x => ht x a i * f x) ≤ n) :
    cell L s t j u v w (fun x => chosen o a x * f x) ≤ 2*n := by
  obtain ⟨i,k,d,r,nw⟩ := Sora.other (o a)
  have y (x : Box 6) : chosen o a x = ht x a i + ht x a k := by
    unfold chosen; rw [Sora.perm3 _ d r nw]; simp [d,r]
  simp only [y,Nat.add_mul,cell_add]
  have := p i d; have := p k r; omega

theorem binary_cap (h : Double L) (d : Six s t j a b c) (o : I → Letter) (u v w : Letter) :
    cell L s t j u v w (fun x => chosen o a x * (chosen o b x * chosen o c x)) ≤ 16 := by
  apply chosen_cell _ _ _ _ _ _ _ _ _ _ (n:=8)
  intro i _
  have r : cell L s t j u v w (fun x => chosen o b x * (ht x a i * chosen o c x)) ≤ 8 := by
    apply chosen_cell _ _ _ _ _ _ _ _ _ _ (n:=4)
    intro k _
    have z : cell L s t j u v w (fun x => chosen o c x * (ht x a i * ht x b k)) ≤ 4 := by
      apply chosen_cell _ _ _ _ _ _ _ _ _ _ (n:=2)
      intro l _
      simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using point_cap h d u v w i k l
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using z
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using r

end Ternary.Kestrel
