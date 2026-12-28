import Ternary.JacamarColumn

/-! The sum of three sixes cannot be odd. -/
namespace Ternary.Jacamar
open Lower Chart
set_option maxHeartbeats 2440000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem parity {p a b c x y z : Nat} (cap : x+y+z≤93+p) (top : p≤5)
    (u : tariff p a x) (v : tariff p b y) (w : tariff p c z)
    (tot : 2*p+a+b+c=25) : False := by
  unfold tariff at u v w
  by_cases g : p=5
  · omega
  have ea := u.2.1 (by omega)
  have eb := v.2.1 (by omega)
  have ec := w.2.1 (by omega)
  omega

theorem reject_points (h : Double L) (m : L.length=78) (A : C L 0=2)
    (B : C L 1=0) (K : C L 2=14) (T : C L 3=15) : False := by
  obtain ⟨s,u,a,b,c,t,j,f⟩ := Bateleur.have_frame h m
  obtain ⟨es,_,y,pt,pj,x₀,x₁⟩ := separated h A B K T f
  have z := reorder f.sep
  have := Kingbird.pair_sum L z
  obtain ⟨_,_,_,_,_,_,ta,tb,tc,ja,jb,jc,_⟩ := z
  unfold Cockatiel.span at x₀ x₁
  exact parity (budget h A B K T f) y
    (charge h A B K ta ja pt pj (by omega) (by omega))
    (charge h A B K tb jb pt pj (by omega) (by omega))
    (charge h A B K tc jc pt pj (by omega) (by omega)) (by omega)

/-- No points, five lines, and just two possible seven-term lists. -/
theorem two_lists (h : Double L) (m : L.length=78) :
    C L 0=0 ∧ C L 1=5 ∧ C L 6=7 ∧
    ((C L 2=8 ∧ C L 3=21 ∧ C L 4=24 ∧ C L 5=13) ∨
     (C L 2=10 ∧ C L 3=16 ∧ C L 4=28 ∧ C L 5=12)) := by
  rcases Potoo.three_lists h m with ⟨a,b,c,d,e,f,g⟩|⟨a,b,c,d,e,f,g⟩|⟨a,b,c,d,_⟩
  · exact ⟨a,b,g,.inl ⟨c,d,e,f⟩⟩
  · exact ⟨a,b,g,.inr ⟨c,d,e,f⟩⟩
  exact (reject_points h m a b c d).elim

end Ternary.Jacamar
