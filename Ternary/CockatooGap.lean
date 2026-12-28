import Ternary.CockatooEight

/-! Two vacancies would leave at most seven occupied cells. -/
namespace Ternary.Cockatoo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem vacancy (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l r : Letter) :
    ∃ v w, cell L s t j u v w (tone a b l r (wing s t j u))=0 := by
  apply Classical.byContradiction
  intro no
  let f := fun v w => cell L s t j u v w (tone a b l r (wing s t j u))
  have p (v w : Letter) : 1≤f v w :=
    Nat.pos_of_ne_zero (fun q => no ⟨v,w,q⟩)
  have g := sum_bound (fun v => sum_bound (p v))
  change 9≤Kestrel.surface f at g
  unfold f at g
  rw [eight_cells h d e] at g
  have := panel_cap h d e l r
  omega

theorem two_gaps {f : Letter → Letter → Nat}
    (p : ∀ v w, f v w ≤ 1) (n : Kestrel.surface f=8)
    (k : f u v=0) (g : f w z=0) : u=w ∧ v=z := by
  obtain ⟨i,o,iu,ou,io⟩ := Sora.other u
  obtain ⟨y,x,yv,xv,yx⟩ := Sora.other v
  have r (t : Letter) : sum3 (f t) ≤ 3 := sum_bound (g:=fun _ => 1) (p t)
  have a : sum3 (f u) ≤ 2 := by
    rw [Sora.perm3 _ yv xv yx]
    have := p u y; have := p u x
    omega
  have eq : u=w := by
    by_cases q : u=w
    · exact q
    obtain ⟨l,ul,wl⟩ := third_letter u w
    have b : sum3 (f w)≤2 := by
      obtain ⟨i,j,iz,jz,ij⟩ := Sora.other z
      rw [Sora.perm3 _ iz jz ij]
      have := p w i; have := p w j
      omega
    unfold Kestrel.surface at n
    rw [Sora.perm3 _ (Ne.symm q) ul.symm wl] at n
    have := r l
    omega
  subst w
  refine ⟨rfl,?_⟩
  by_cases q : v=z
  · exact q
  obtain ⟨l,vl,zl⟩ := third_letter v z
  unfold Kestrel.surface at n
  rw [Sora.perm3 _ iu ou io] at n
  have b : sum3 (f u)≤1 := by
    rw [Sora.perm3 _ (Ne.symm q) vl.symm zl]
    have := p u l
    omega
  have := r i
  have := r o
  omega

end Ternary.Cockatoo
