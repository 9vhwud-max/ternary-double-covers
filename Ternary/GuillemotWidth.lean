import Ternary.GuillemotExclusion

/-! At most four minimum planes and at least 284 pair sides. -/
namespace Ternary.Guillemot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem three_budget (l : many L s+many L t+many L j≤4)
    (r : ∀ i, Ready L i → i=s ∨ i=t ∨ i=j) : sumI (many L)≤4 := by
  have k (i : I) : many L i ≤
      many L s*(if i=s then 1 else 0)+many L t*(if i=t then 1 else 0)+
        many L j*(if i=j then 1 else 0) := by
    by_cases n : many L i=0
    · omega
    rcases r i ((count_axis L i).2.2 (by omega)) with x|x|x <;>
      rw [x] <;> simp only [ite_true,Nat.mul_one] <;> omega
  have q := sumI_mono k
  rw [sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_mul,sumI_delta,sumI_delta,sumI_delta] at q
  exact Nat.le_trans q (by simpa using l)

theorem four_marks (h : Double L) (m : L.length=78) : sumI (many L)≤4 := by
  classical
  by_cases w : ∃ s, Ready L s
  · obtain ⟨s,rs⟩ := w
    obtain ⟨t,j,r,st,sj,tj⟩ := contains_three h rs
    have := Grouse.two h m s; have := Grouse.two h m t; have := Grouse.two h m j
    have a (p : 2≤many L s) (q : 2≤many L t) := st (only_one h m p q)
    have b (p : 2≤many L s) (q : 2≤many L j) := sj (only_one h m p q)
    have c (p : 2≤many L t) (q : 2≤many L j) := tj (only_one h m p q)
    apply three_budget (s:=s) (t:=t) (j:=j) _ r
    by_cases p : 2≤many L s
    · have x : ¬2≤many L t := a p
      have y : ¬2≤many L j := b p
      omega
    by_cases y : 2≤many L t
    · have x : ¬2≤many L j := c y
      omega
    omega
  have z (s : I) : many L s=0 := by
    have p := (count_axis L s).2.2
    have g : ¬0<many L s := fun y => w ⟨s,p y⟩
    omega
  simp [sumI,z]

theorem floor752 (h : Double L) (m : L.length=78) :
    752≤Skylark.W L ∧ 284≤total L pairs := by
  have r := sumI_mono (count_cost h)
  have g : sumI (fun _ : I => 126) = 756 := by rfl
  rw [g,sumI_add,total_depth] at r
  have := four_marks h m
  unfold Skylark.W
  rw [total_plus,total_const] at r ⊢
  omega

end Ternary.Guillemot
