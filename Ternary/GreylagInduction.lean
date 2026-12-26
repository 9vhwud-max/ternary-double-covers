import Ternary.GreylagPolicy

/-! Simultaneous induction with and without the point tests. -/
namespace Ternary.Greylag
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar
variable {j d : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}

theorem base (A : List (List (Box 0))) (M : List (Box 0))
    (h : regular A) :
    groups A + (total A (fun C => bit C ()) + total M (mark ())) ≤ size A M := by
  have hm : total M (mark (d:=0) ()) = M.length := by
    induction M with
    | nil => rfl
    | cons b M ih =>
      rw [total_cons,ih,List.length_cons,show mark (d:=0) () b=1 by rfl,Nat.add_comm]
  have ht : groups A + total A (fun C => bit C ()) ≤ total A List.length := by
    unfold groups
    induction A with
    | nil => exact Nat.le_refl _
    | cons C A ih =>
      have hi := ih (fun D hd => h D (by simp [hd]))
      have ev := (h C List.mem_cons_self).1 ()
      have eq : total C (vol (d:=0) ()) = C.length := by
        change total C (fun _ => 1)=_
        rw [total_const,Nat.one_mul]
      rw [total_cons,total_cons,total_cons]
      have hC : live C+bit C () ≤ C.length := by
        rw [eq] at ev
        unfold bit live
        rw [eq]
        split <;> omega
      omega
  unfold size
  omega

/-- Requiring only the windows with a star costs at most one unit.
This statement and the full test are proved together. -/
theorem induction_bound (A : List (List (Box j))) (M : List (Box j))
    (δ : Nat) (hd : δ≤1) (hr : regular A) (ht : Test A M δ) :
    2^j+groups A ≤ size A M+δ := by
  induction j generalizing δ with
  | zero =>
    have hx := base A M hr
    by_cases e : δ=0
    · have := ht () (.inl e)
      omega
    omega
  | succ j ih =>
    have hs (u : Cut) : policy A δ u ≤ 1 := by
      unfold policy; split
      · exact toll_small _
      exact hd
    have hw := four_mono (f:=fun u => 2^j+groups (descend u A))
      (g:=fun u => size (descend u A) (crop u M)+policy A δ u)
      (fun u => ih _ _ _ (hs u) (regular_children hr u) (inherit_test hr ht u))
    rw [four_add,four_add,step_cost] at hw
    have hg := step_groups A
    have c : four (fun _ => 2^j) = 4*2^j := by simp only [four];omega
    have p : four (policy A δ) = 3*δ+toll A := by
      simp [four,policy];omega
    rw [c,p] at hw
    rw [Nat.pow_succ]
    omega

theorem full_test (hr : regular A) (ht : Test A M 0) :
    2^j+groups A ≤ size A M := induction_bound A M 0 (by decide) hr ht

end Ternary.Greylag
