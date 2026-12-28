import Ternary.BateleurUnique

/-! The entire multiset of eighteen plane sizes is forced. -/
namespace Ternary.Bateleur
open Lower Chart
set_option maxHeartbeats 2410000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem profile (h : Double L) (m : L.length=78) (s : I) :
    depth L s+many L s=126 := by
  obtain ⟨p,q⟩ := unique h m
  symm
  apply Petrel.each_eq (F:=fun _ : I => 126) (G:=fun i => depth L i+many L i)
    (count_cost h) _ s
  rw [sumI_add,total_depth,p]
  change Skylark.W L+1≤756
  exact Nat.le_of_eq (by rw [q])

theorem section_size (h : Double L) (m : L.length=78) (s : I) (u : Letter) :
    (restrictList L s u).length=41 ∨ (restrictList L s u).length=42 := by
  have p := profile h m s
  have f (v : Letter) := five_exact.2 _ (restrict_double h s v)
  have := f 0; have := f 1; have := f 2
  unfold depth many at p
  rcases three_letters u with rfl|rfl|rfl <;>
    split at p <;> split at p <;> split at p <;> omega

theorem have_frame (h : Double L) (m : L.length=78) :
    ∃ s u a b c t j, Frame L s u a b c t j := by
  have p := (unique h m).1
  have y : ∃ s, 0<many L s := by
    apply Classical.byContradiction
    intro n
    have x (i : I) : many L i=0 := by
      have k : ¬0<many L i := fun l => n ⟨i,l⟩
      omega
    simp [sumI,x] at p
  obtain ⟨s,r⟩ := y
  obtain ⟨u,l⟩ := (count_axis L s).2.2 r
  exact ⟨s,u,frame_of_minimum h l⟩

theorem spectrum (h : Double L) (m : L.length=78) :
    ∃ s u, (restrictList L s u).length=41 ∧
    ∀ i v, (i≠s ∨ v≠u) → (restrictList L i v).length=42 := by
  obtain ⟨s,u,a,b,c,t,j,f⟩ := have_frame h m
  have k : (restrictList L s u).length=41 := f.minimum
  have y : many L s=1 := by
    have z := no_double_mark h m s
    have w : 1≤many L s := by
      unfold many
      rcases three_letters u with rfl|rfl|rfl <;> simp only [k,ite_true] <;> omega
    omega
  refine ⟨s,u,k,?_⟩
  intro i v z
  have p := section_size h m i v
  by_cases d : i=s
  · subst i
    have z₀ := profile h m s
    rw [y] at z₀
    have b₁ := section_size h m s 0
    have b₂ := section_size h m s 1
    have b₃ := section_size h m s 2
    unfold depth at z₀
    rcases three_letters u with rfl|rfl|rfl <;>
      rcases three_letters v with rfl|rfl|rfl <;> omega
  have e := Sora.sum_two_le (many L) d
  rw [(unique h m).1,y] at e
  have n : many L i=0 := by omega
  unfold many at n
  rcases three_letters v with rfl|rfl|rfl <;>
    split at n <;> split at n <;> split at n <;> omega

end Ternary.Bateleur
