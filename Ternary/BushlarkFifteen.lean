import Ternary.BushlarkPlanes

/-! The fifteen-edge floor, and both equality lists. -/
namespace Ternary.Bushlark
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem crossing (h : Double L) (m : L.length=78) (z : sumI (many L)=2) :
    ∃ s t j a b c d e i u v, Frame L s u a b c t j ∧ Frame L t v d e i s j := by
  obtain ⟨s,u,a,b,c,t,j,f⟩ := exists_frame h m
  have r : ∃ i, s≠i ∧ Ready L i := by
    apply Classical.byContradiction; intro w
    have p : many L=fun i => many L s*(if i=s then 1 else 0) := by
      funext i
      by_cases k : i=s
      · simp [k]
      have y : ¬0<many L i := fun q => w ⟨i,Ne.symm k,(count_axis L i).2.2 q⟩
      simp [k,show many L i=0 by omega]
    rw [p,sumI_mul,sumI_delta,Nat.mul_one] at z
    have := no_double_mark h m s
    omega
  obtain ⟨i,y,n⟩ := r
  have l := only_J h m f y n
  obtain ⟨v,w⟩ := n
  rcases l with l|l
  · subst i
    cases Violet.reverse h w y.symm (f.main h) with
    | main g => exact ⟨s,t,j,a,b,c,_,_,_,u,v,f,g⟩
  subst i
  cases Violet.reverse h w y.symm (f.ij.main h) with
  | main g => exact ⟨s,j,t,a,b,c,_,_,_,u,v,f.ij,g⟩

theorem edge_floor (h : Double L) (m : L.length=78) (A : C L 0=0) (B : C L 1=3) :
    15≤C L 2 := by
  have := exclude h m A B
  have := vol6 h; have := size6 L
  obtain ⟨s,u,a,b,c,t,j,f⟩ := exists_frame h m
  have := seven_masks h m f.sep
  have := first_plane h A B f
  have p : Skylark.W L = 6*L.length+total L pairs := by
    unfold Skylark.W; rw [total_plus,total_const]
  rw [sum6 L (fun k => k)] at p
  rcases remaining_marks h m with z|⟨z,w⟩
  · omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,g,k⟩ := crossing h m z
  have := two_planes h m A B g k
  omega

theorem critical (h : Double L) (m : L.length=78) (A : C L 0=0)
    (B : C L 1=3) (c : C L 2=15) :
    C L 6=7 ∧ ((Skylark.W L=755 ∧ sumI (many L)=1 ∧ C L 3=12 ∧ C L 4=29 ∧ C L 5=12) ∨
      (Skylark.W L=754 ∧ sumI (many L)=2 ∧ C L 3=14 ∧ C L 4=26 ∧ C L 5=13)) := by
  obtain ⟨s,u,x,y,z,t,j,f⟩ := exists_frame h m
  have := seven_masks h m f.sep
  have := first_plane h A B f
  have := vol6 h; have := size6 L
  have p : Skylark.W L = 6*L.length+total L pairs := by
    unfold Skylark.W; rw [total_plus,total_const]
  rw [sum6 L (fun k => k)] at p
  rcases remaining_marks h m with r|⟨r,w⟩
  · omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,g,k⟩ := crossing h m r
  have := two_planes h m A B g k
  omega

end Ternary.Bushlark
