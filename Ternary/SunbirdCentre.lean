import Ternary.SunbirdCuts

/-! A common hole fixes the entire transverse frame. -/
namespace Ternary.Sunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- A single rear line meeting both marks determines both centres. -/
theorem line_flags (f : Frame L s u a b c t j) {x : Box 6}
    (p : x∈L) (z : ht x s u=1) (r : back s t j x=1) :
    bit x a=0 ∧ bit x b=0 ∧ bit x c=1 := by
  have n := Palmchat.accepts f p
  rw [z,Nat.one_mul] at n
  rw [J_back f] at r
  unfold ban at n
  split at n <;> grind

theorem align_hole (h : Double L) (f : Frame L s u a b c t j) (n : Minimum L t v)
    (p : weak L s t j u v w=1) : Frame L t v a b c s j := by
  obtain ⟨_,q,_⟩ := alternative h (show Slot L true s t j u from ⟨a,b,c,f⟩) v w
  rw [p] at q
  have n₁ : 0<Kestrel.count L s t j 1 u v w := by omega
  obtain ⟨x,px,live⟩ := Blackbird.obtain_point n₁
  have hs : ht x s u=1 := by
    rcases hit_cases x s u with z|z
    · simp [z] at live
    exact z
  have ht' : ht x t v=1 := by
    rcases hit_cases x t v with z|z
    · simp [z] at live
    exact z
  have r : back s t j x=1 := by
    by_cases z : back s t j x=1
    · exact z
    simp [rk,Kestrel.mark,z] at live
  have r' : back t s j x=1 := by
    simp only [back,front] at r ⊢
    omega
  obtain ⟨_,_,_,st,_,_,_,_,_,_,_,_,_,_,_,all⟩ := f.sep
  have q₁ := line_flags f px hs r
  have E := Violet.reverse h n st.symm (f.main h)
  cases E with
  | @main d e i _ g =>
    have q₂ := line_flags g px ht' r'
    obtain ⟨td,te,ti,_,_,de,di,ds,dj,ei,es,ej,is₀,ij,_⟩ := g.sep
    have m : i=c := by
      rcases all i with l|l|l|l|l|l <;> grind -lia
    subst i
    have z : (d=a ∧ e=b) ∨ (d=b ∧ e=a) := by
      have := all d; have := all e
      grind -lia
    rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact g
    exact g.ab

end Ternary.Sunbird
