import Ternary.GalahCharges

/-! Count only columns seen in weak sections. -/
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

def weakHits (L : List (Box 6)) (i j : I) (v : Letter) :=
  if Petrel.weak (restrictList L i v)=1 then Y L i j v else 0

def column (L : List (Box 6)) (i j : I) := sum3 (weakHits L i j)

theorem count_hits (L : List (Box 6)) (i : I) : sumI (column L i)=6*Wk L i := by
  have r (v : Letter) : sumI (fun j => weakHits L i j v)=6*Petrel.weak (restrictList L i v) := by
    by_cases w : Petrel.weak (restrictList L i v)=1
    · simp only [weakHits,w,ite_true,sumY]
      unfold Petrel.weak at w; split at w <;> omega
    have e : Petrel.weak (restrictList L i v)=0 := by
      unfold Petrel.weak at w ⊢; split at w
      · exact (w rfl).elim
      · rename_i t; rw [ite_eq_right t]
    simp [weakHits,e,sumI_zero]
  change sumI (fun j => column L i j)=6*Wk L i
  simp only [column,sum3,sumI_add,r,Wk,Petrel.lineSum]
  omega

theorem column_cap (L : List (Box 6)) (d : i≠j) : column L i j≤Xi L j+2*Xij L i j := by
  have a (v : Letter) : weakHits L i j v≤Y L i j v := by
    unfold weakHits; split <;> omega
  have := a 0; have := a 1; have := a 2
  have q := Y_sum L i j d
  unfold sum3 at q
  unfold column sum3; omega

theorem free_column (h : Double L) (d : i≠j) (x : Xi L j=0) :
    column L i j≤6*extra L i j := by
  have c := column_cap L d
  simp only [extra,x,ite_true]
  by_cases k : 3≤Xij L i j
  · omega
  have a (v : Letter) : weakHits L i j v=0 := by
    unfold weakHits
    split
    · rename_i w
      obtain ⟨t,p⟩ := two_cut L i j d v
      have := Petrel.weak_column (restrict_double h i v) w t
      have := Y_cap L i j d v
      omega
    rfl
  simp [column,sum3,a]

end Ternary.Galah
