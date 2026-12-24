import Ternary.KestrelACost

/-! Three saturated directions and the common binary subcube. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

def planeWeight (o : I → Letter) (a b c : I) : Weight :=
  fun x => chosen o a x * heavy a b c x

theorem A_bound (h : Double L) (z : Six s t j a b c) (o : I → Letter) (u v w : Letter) :
    cell L s t j u v w (planeWeight o a b c) ≤ 8 :=
  chosen_cell _ _ _ _ _ _ _ o _ _ (fun i _ => cap_four h z u v w i)

theorem A_match (h : Block L o false a b c) (z : Six s t j a b c) (u v w : Letter) :
    cell L s t j u v w (planeWeight o a b c) = 8 := by
  apply cube_cap (g:=fun _ _ _ => 8) (A_bound h.cov z o) _ u v w
  rw [cube_const,cube_cell]
  have e (x : Box 6) : front s t j x = back a b c x := (back_eq (flipSix z) x).symm
  refine Eq.trans ?_ (A_cut h)
  apply congrArg (total L); funext x
  simp only [planeWeight,e,Nat.mul_left_comm]

theorem corner_one {i k l : Nat} (a : 1 ≤ i ∧ i ≤ 2) (b : 1 ≤ k ∧ k ≤ 2)
    (c : 1 ≤ l ∧ l ≤ 2) : 2*(i+k+l) ≤ 6+i*(k*l) := by
  have p : i=1 ∨ i=2 := by omega
  have q : k=1 ∨ k=2 := by omega
  have r : l=1 ∨ l=2 := by omega
  rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> rcases r with rfl|rfl <;> decide

theorem joint_binary (o : I → Letter) (a b c : I) (x : Box 6) :
    2*(planeWeight o a b c x + planeWeight o b c a x + planeWeight o c a b x) ≤
      6*heavy a b c x + chosen o a x * (chosen o b x * chosen o c x) := by
  unfold planeWeight; rw [← heavy_rot a b c,← heavy_rot b c a,← heavy_rot a b c]
  by_cases f : front a b c x=3
  · obtain ⟨d,e,g⟩ := flag3 _ _ _ _ f
    have r := choose_le o a x; have p := choose_le o b x; have q := choose_le o c x
    simp only [heavy,mark,f,ite_true,Nat.mul_one]
    exact corner_one (by omega) (by omega) (by omega)
  simp [heavy,mark,f]

/-- The binary subcube resolves the last integer ambiguity: five full
boxes are insufficient even though the ternary volume allows them. -/
theorem A_six (h : Block L o false a b c) (z : Six s t j a b c) (u v w : Letter) :
    count L s t j 3 u v w = 6 := by
  have e := cell_le (L:=L) (s:=s) (t:=t) (j:=j) (u:=u) (v:=v) (w:=w)
    (fun x _ _ _ _ => joint_binary o a b c x)
  simp only [cell_scale,cell_add,A_match h z,A_match h.rot (backSix z),
    A_match h.rot.rot (rearSix z)] at e
  have f : cell L s t j u v w (heavy a b c) = count L s t j 3 u v w := by
    rw [heavy_eq z]; rfl
  have := binary_cap h.cov z o u v w
  have := (volume3 h.cov z u v w).1
  omega

end Ternary.Kestrel
