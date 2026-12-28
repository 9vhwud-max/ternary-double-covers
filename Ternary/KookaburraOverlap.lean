import Ternary.KookaburraTotal

/-! No common rank-one or rank-two rear at a clean crossing. -/
namespace Ternary.Kookaburra
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem part_bound {x : Box 6} (F : Box 6 → Nat) (p : x∈L) :
    F x≤total L F := by
  induction L with
  | nil => simp at p
  | cons y l ih =>
    change F x≤F y+total l F
    rcases List.mem_cons.mp p with rfl|z
    · omega
    have := ih z; omega

theorem no_overlap (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (n : Minimum L t v) {k : Nat} (l : k=1 ∨ k=2) {x : Box 6} (mem : x∈L)
    (p : ht x s u=1) (q : ht x t v=1) (r : back s t j x=k) : False := by
  have z : ∃ w, ht x j w=1 := by
    have := hit_sum x j
    unfold sum3 at this
    have := hit_cases x j 0; have := hit_cases x j 1; have := hit_cases x j 2
    by_cases e : ht x j 0=1
    · exact ⟨0,e⟩
    by_cases g : ht x j 1=1
    · exact ⟨1,g⟩
    exact ⟨2,by omega⟩
  obtain ⟨w,e⟩ := z
  have g := alternative h (show Slot L true s t j u from ⟨a,b,c,f⟩) v w
  rw [clean h m f n] at g
  have w₀ : 0<Kestrel.count L s t j k u v w := by
    unfold Kestrel.count
    refine Nat.lt_of_lt_of_le ?_ (part_bound _ mem)
    simp [rk,Kestrel.mark,p,q,r,e]
  rcases l with rfl|rfl <;> omega

theorem two_four (f : Frame L s u a b c t j) :
    total L (rearCut s t j u 2)=4 := by
  unfold rearCut
  simp only [rk,J_back f]
  exact f.cost (fun a b c _ _ => Kestrel.mark (a+b+c) 2)

theorem pay_shelf (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) {k : Nat} (l : k=1 ∨ k=2) :
    total L (rearCut s t j u k)+total L (rearCut t s j v k)≤tally L a b c (shelf k) := by
  rw [← total_plus]
  apply total_le; intro x mem
  have rev : back t s j x=back s t j x := by unfold back front; omega
  have mass := f.sep.mass x
  have bs := Kestrel.bits x s; have bt := Kestrel.bits x t
  simp only [rearCut,rk,rev,Kestrel.mark,shelf,←J_back f]
  by_cases r : back s t j x=k
  · have a₀ : back s t j x=1 ∨ back s t j x=2 := by omega
    have p₀ := J_shape (show Slot L true s t j u from ⟨a,b,c,f⟩) mem
    have t₀ := J_shape (show Slot L true t s j v from ⟨d,e,i,g⟩) mem
    have b₀ := no_overlap h m f g.minimum l mem
    have z := J_back f x
    rw [rev] at t₀
    rcases hit_cases x s u with p|p <;> rcases hit_cases x t v with q|q <;>
      simp only [p,q,r,ite_true] <;> grind
  simp [r]

end Ternary.Kookaburra
