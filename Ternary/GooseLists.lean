import Ternary.GooseOrder

/-! The eleven-edge case forces a unique minimum and one of two rank lists. -/
namespace Ternary.Goose
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem Sparse.one_mark (r : Sparse L) (m : L.length=78) : sumI (many L)=1 := by
  have y := remaining_marks r.cov m
  by_cases p : ∃ s, Ready L s
  · obtain ⟨s,n⟩ := p
    have u : many L=fun t => many L s*(if t=s then 1 else 0) := by
      funext t
      by_cases q : t=s
      · simp [q]
      have k : ¬ 0<many L t := fun a => q (same_axis r m ((count_axis L t).2.2 a) n)
      simp [q,show many L t=0 by omega]
    have b : sumI (many L)=many L s := by
      rw [u,sumI_mul,sumI_delta,Nat.mul_one]; simp
    have := no_double_mark r.cov m s
    omega
  have z (s : I) : many L s=0 := by
    have k : ¬0<many L s := fun a => p ⟨s,(count_axis L s).2.2 a⟩
    omega
  simp [sumI,z] at y

/-- Every size-78 cover with the first three counts (0,3,11) has exactly
one minimum section. Its remaining ranks obey one of just two lists. -/
theorem two_lists (h : Double L) (m : L.length=78)
    (a : C L 0=0) (b : C L 1=3) (c : C L 2=11) :
    sumI (many L)=1 ∧ Skylark.W L=755 ∧ 4≤across L hot ∧
    ((C L 3=20 ∧ C L 4=26 ∧ C L 5=10 ∧ C L 6=8) ∨
     (C L 3=22 ∧ C L 4=21 ∧ C L 5=14 ∧ C L 6=7)) := by
  have r : Sparse L := ⟨h,a,b,c⟩
  have z := r.one_mark m
  have w : Skylark.W L=755 := by have := remaining_marks h m; omega
  refine ⟨z,w,((concentration h m).2.2.2 z).2,?_⟩
  have q : ∃ s, Ready L s := by
    apply Classical.byContradiction; intro n
    have v (s : I) : many L s=0 := by
      have k : ¬0<many L s := fun x => n ⟨s,(count_axis L s).2.2 x⟩
      omega
    simp [sumI,v] at z
  obtain ⟨s,u,p⟩ := q
  obtain ⟨a₁,b₁,c₁,t,j,f⟩ := frame_of_minimum h p
  have := seven_masks h m f.sep
  have x := top763 h m
  have y : total L pairs=287 := by
    unfold Skylark.W at w
    rw [total_plus,total_const] at w; omega
  rw [sum6 L (fun k => k)] at y
  have := size6 L; have := vol6 h
  omega

end Ternary.Goose
