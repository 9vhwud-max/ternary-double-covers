import Ternary.GoldfinchExclusion

/-! At most three minimum planes altogether at size seventy-eight. -/
namespace Ternary.Goldfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}

theorem budget {z₀ : Nat} (l : many L s+many L t+many L j≤z₀)
    (r : ∀ i, Ready L i → i=s ∨ i=t ∨ i=j) : sumI (many L)≤z₀ := by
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


theorem single_axis (h : Double L) (m : L.length=78)
    (d : ∀ t, Ready L t → t=s) : sumI (many L)≤2 := by
  have k (i : I) : many L i≤2*(if i=s then 1 else 0) := by
    by_cases l : many L i=0
    · omega
    rw [d i ((count_axis L i).2.2 (by omega))]
    simp [Grouse.two h m s]
  have x := sumI_mono k
  rw [sumI_mul,sumI_delta] at x
  exact x

theorem two_axis (h : Double L) (m : L.length=78)
    (s2 : 2≤many L s) : sumI (many L)≤3 := by
  classical
  rcases Chough.reduced h m s2 with ⟨t,j,_,st,sj,a,e⟩|e
  · have k := Grouse.two h m s
    obtain ⟨α,q⟩ := has_skip (s:=s) (L:=L) (by omega)
    have d : Band L s t j α := fun u n => e u (q u n)
    have i : ¬2≤many L t := fun r => st (only_one h m s2 r)
    have o : ¬2≤many L j := fun r => sj (only_one h m s2 r)
    have p (x : 0<many L t) (y : 0<many L j) :=
      no_four h m d ((count_axis L t).2.2 x) ((count_axis L j).2.2 y)
    apply budget (s:=s) (t:=t) (j:=j) _ a
    by_cases b : 0<many L t
    · have nb : ¬0<many L j := p b
      omega
    omega
  have := single_axis h m e
  omega

theorem three_marks (h : Double L) (m : L.length=78) : sumI (many L)≤3 := by
  classical
  by_cases y : ∃ s, 2≤many L s
  · obtain ⟨s,n⟩ := y
    exact two_axis h m n
  by_cases q : ∃ s, Ready L s
  · obtain ⟨s,n⟩ := q
    obtain ⟨t,j,r,_,_,_⟩ := contains_three h n
    have k (i : I) : many L i<2 := Nat.lt_of_not_ge (fun b => y ⟨i,b⟩)
    have := k s; have := k t; have := k j
    exact budget (s:=s) (t:=t) (j:=j) (by omega) r
  have z (s : I) : many L s=0 := by
    have p : ¬0<many L s := fun a => q ⟨s,(count_axis L s).2.2 a⟩
    omega
  simp [sumI,z]

theorem floor753 (h : Double L) (m : L.length=78) :
    753≤Skylark.W L ∧ 285≤total L pairs := by
  have r := sumI_mono (count_cost h)
  have g : sumI (fun _ : I => 126) = 756 := by rfl
  rw [g,sumI_add,total_depth] at r
  have := three_marks h m
  unfold Skylark.W
  rw [total_plus,total_const] at r ⊢
  omega

end Ternary.Goldfinch
