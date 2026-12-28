import Ternary.GuillemotCore

/-! A weak intersection needs seven boxes with no front pair. -/
namespace Ternary.Guillemot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- A weak point simultaneously selected on both axes consumes
at least seven occurrences singleton on all three front axes. -/
theorem seven_small (h : Double L) (d : Slot L true s t j u) (g : Slot L true t j s v)
    (p : weak L s t j u v w=1) : 7≤total L (small s t j) := by
  obtain ⟨_,k,l⟩ := alternative h d v w
  have e : cell L s t j u v w (live s t j)=7 := by
    unfold live
    rw [cell_add]
    unfold Kestrel.count at k l
    omega
  have z : cell L s t j u v w (live s t j) ≤ cell L s t j u v w (small s t j) := by
    apply cell_le
    intro x q i m _
    have y := (J_shape d q i).2
    have r := (J_shape g q m).2
    rw [← back_rot s t j] at r
    by_cases a : back s t j x=1
    · obtain ⟨t,j⟩ := y (.inl a)
      have s := (r (.inl a)).2
      simp [live,small,rk,Kestrel.mark,front,a,s,t,j]
    by_cases b : back s t j x=2
    · obtain ⟨t,j⟩ := y (.inr b)
      have s := (r (.inr b)).2
      simp [live,small,rk,Kestrel.mark,front,b,s,t,j]
    simp [live,rk,Kestrel.mark,a,b]
  rw [e] at z
  apply Nat.le_trans z
  apply total_le
  intro x _
  rcases hit_cases x s u with a|a <;> rcases hit_cases x t v with b|b <;>
    rcases hit_cases x j w with c|c <;> simp [a,b,c]

theorem holes (h : Double L) (d : Band L s t j α) :
    cube (fun u v w => if u=α then 0 else weak L s t j u v w) = 2 := by
  obtain ⟨v,w,n,m,p⟩ := Sora.other α
  unfold cube
  rw [Sora.perm3 _ n m p]
  have a := one_hole h (d v n)
  have b := one_hole h (d w m)
  simp only [n,m,ite_true,ite_false]
  rw [a,b]
  rfl

end Ternary.Guillemot
