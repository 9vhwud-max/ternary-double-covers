import Ternary.KookaburraOverlap

/-! Three bounds on the number of point, line and pair occurrences. -/
namespace Ternary.Kookaburra
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem low_counts (h : Double L) (m : L.length=78)
    (f : Frame L s u a b c t j) (g : Frame L t v d e i s j) :
    15≤tally L a b c tile ∧ 6≤tally L a b c (shelf 1) ∧ 8≤tally L a b c (shelf 2) := by
  have p := pay_shelf h m f g (Or.inl rfl)
  have q := pay_shelf h m f g (Or.inr rfl)
  rw [one_three f,one_three g] at p
  rw [two_four f,two_four g] at q
  exact ⟨tiles h m f g,p,q⟩

theorem caps (h : Double L) (m : L.length=78)
    (f : Frame L s u a b c t j) (g : Frame L t v d e i s j) :
    tally L a b c hot1≤2918 ∧ tally L a b c hot2≤5148 := by
  have y : price L≤514 := by
    have := weight h m f.sep
    have := remaining_marks h m
    unfold price; omega
  have p := reorder f.sep
  have t : 324≤scaleR L a b c := (Caracara.demand h p).1
  have := first_id L p; have := next_id L p
  have := centre_rate h a; have := centre_rate h b; have := centre_rate h c
  have := mix502 h f g
  have := low_counts h m f g
  omega

theorem tallies (L : List (Box 6)) (a b c : I) :
    763*C L 0+366*C L 1+72*C L 2≤tally L a b c hot1 ∧
    763*C L 0+298*C L 1+72*C L 2+68*tally L a b c (shelf 1)≤tally L a b c hot1 ∧
    1098*C L 0+516*C L 1+216*C L 2≤tally L a b c hot2 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [C,tally,←total_scale,←total_plus] <;>
    apply total_le <;> intro x _
  · unfold hot1 tag; omega
  · by_cases h : bit x a+bit x b+bit x c=1
    · by_cases k : pairs x=1
      · simp [shelf,hot1,tag,h,k]
      by_cases v : pairs x=2
      · simp [shelf,hot1,tag,h,v]
      simp [shelf,h,k,v]; unfold hot1 tag; omega
    simp [shelf,h]; unfold hot1 tag; omega
  unfold hot2 tag; omega

theorem three_caps (h : Double L) (m : L.length=78) (z : sumI (many L)=2) :
    763*C L 0+366*C L 1+72*C L 2≤2918 ∧
    763*C L 0+298*C L 1+72*C L 2≤2510 ∧
    1098*C L 0+516*C L 1+216*C L 2≤5148 := by
  obtain ⟨s,t,j,a,b,c,d,e,i,u,v,f,g⟩ := crossing h m z
  have := caps h m f g
  have := tallies L a b c
  have := low_counts h m f g
  omega

end Ternary.Kookaburra
