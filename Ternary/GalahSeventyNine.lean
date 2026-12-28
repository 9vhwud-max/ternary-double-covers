import Ternary.GalahPressure

/-! No size-78 cover in dimension six. -/
namespace Ternary.Galah
open Lower Chart
set_option maxHeartbeats 2470000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo Jacamar Saddleback Sheathbill
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

variable {r z : I}

theorem reject_twin (F : Petrel.Twin L r z) (T : C L 3=16)
    (f : Frame L s u a b c t j) : False := by
  obtain ⟨d,w,x,y,v⟩ := forces F T f
  have p := reorder f.sep
  have q : Xi L a=0 ∨ Xi L b=0 ∨ Xi L c=0 := by
    have u := (Cockatiel.readout L p).2.2
    have := F.b
    have := Xi_no_one F.double F.a a
    have := Xi_no_one F.double F.a b
    have := Xi_no_one F.double F.a c
    unfold Cockatiel.head at u; omega
  unfold Cockatiel.span at v
  obtain ⟨i,j,k⟩ := (off_sum F f).2 d
  obtain ⟨ta,tb,tc⟩ := (sixty_six F.double F.a F.b p).2 w
  rcases q with h|h|h
  · exact no_odd F x h y (by omega) i ta
  · exact no_odd F x h y (by omega) j tb
  exact no_odd F x h y (by omega) k tc

theorem exclude78 (h : Double L) : L.length≠78 := by
  intro m
  obtain ⟨r,z,F⟩ := Sheathbill.twins h m
  obtain ⟨s,u,a,b,c,t,j,f⟩ := Bateleur.have_frame h m
  exact reject_twin F (Saddleback.only_ten h m).2.2.2.1 f

/-- Raising the unrestricted lower bound in dimension six. -/
theorem lower6 (h : Double L) : 79≤L.length := by
  have := Umber.lower6 h
  have := exclude78 h
  omega

end Ternary.Galah
