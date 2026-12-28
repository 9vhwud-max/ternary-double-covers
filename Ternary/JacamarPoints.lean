import Ternary.JacamarRates

/-! Concentrating both points without spending any parent lines. -/
namespace Ternary.Jacamar
open Lower Chart
set_option maxHeartbeats 2440000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem empty_lines (B : C L 1=0) (i : I) : nPair L i 1=0 := by
  have := halves L i 1; omega

theorem few_lines (B : C L 1=0) (i : I) (v : Letter) :
    C (restrictList L i v) 1≤nPair L i 2 := by
  rw [←sumY L i v,Kingbird.two_deg]
  unfold Zinc.deg
  apply sumI_mono
  intro j
  by_cases e : i=j
  · subst j; rw [Myrtle.y_self]; exact Nat.zero_le _
  have w := Y_cap L i j e v
  rw [←Kingbird.one_deg,empty_lines B] at w
  omega

theorem points (B : C L 1=0) (i : I) : faceSum L i 0=C L 0 := by
  have p₀ : nPair L i 0=0 := by
    have y : nPair L i 0=total L (fun _ => 0) := by
      apply Sora.same
      intro x _
      have g : pairs x=pairs (shrink x i)+bit x i := pairs_shrink x i
      unfold Chough.bar; split <;> omega
    simpa [total_const] using y
  have := halves L i 0
  have := empty_lines B i
  have t₀ : faceSum L i 0=nGap L i 0+2*nPair L i 1 := Chough.transfer L i 0
  omega

theorem improved (h : Double L) (A : C L 0=2) (B : C L 1=0)
    (q : nPair L i 2≤5) : 112+24*many L i≤costN L i := by
  have w := points B i
  unfold faceSum at w
  have r (v : Letter) := cut_rate (restrict_double h i v)
    (by rcases three_letters v with rfl|rfl|rfl <;> omega)
    (Nat.le_trans (few_lines B i v) q)
  have := r 0; have := r 1; have := r 2
  rw [(via_faces L i).2]
  unfold many faceSum; omega

end Ternary.Jacamar
