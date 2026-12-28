import Ternary.PotooBlanks

/-! The two J positions must be blank but must also be adjacent. -/
namespace Ternary.Potoo
open Lower Chart
set_option maxHeartbeats 2430000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem rate (h : Double L) (i : I) :
    15*C L 0+30*C L 1+60*nPair L i 2≤fine L i+270 := by
  have := balance L i
  have := Honeyeater.base h i
  unfold fine; omega

theorem marked_rate (h : Double L) (f : Frame L s u a b c t j) :
    15*C L 0+30*C L 1+60*nPair L s 2≤markFine L s+270 := by
  have := balance L s
  have := Honeyeater.marked h f
  unfold markFine; omega

theorem reject_seven (h : Double L) (m : L.length=78) (A : C L 0=0) (B : C L 1=7)
    (K : C L 2=5) : False := by
  obtain ⟨s,u,a,b,c,t,j,f⟩ := Bateleur.have_frame h m
  have r := pay h m f
  unfold loss bridge at r
  have q : Petrel.Small L := ⟨h,A,B,by omega⟩
  have u₀ : Xi L t=0 := by
    by_cases e : 0<Xi L t
    · have := q.thick t e; omega
    omega
  have u₁ : Xi L j=0 := by
    by_cases e : 0<Xi L j
    · have := q.thick j e; omega
    omega
  have z := reorder f.sep
  have n : Xij L t j=0 := by
    by_cases e : Xij L t j=0
    · exact e
    have := blank_bound h A B z.2.2.2.2.2.1 u₀ u₁ e
    have := q.four
    omega
  have := rate h a; have := rate h b; have := rate h c
  have := marked_rate h f
  have := Kingbird.pair_sum L z
  omega

end Ternary.Potoo
