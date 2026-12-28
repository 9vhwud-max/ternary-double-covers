import Ternary.JacamarPoints

/-! An integral degree envelope, with 24 paid for each minimum. -/
namespace Ternary.Jacamar
open Lower Chart
set_option maxHeartbeats 2440000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem all_cuts (h : Double L) (i : I) : 108+24*many L i≤costN L i := by
  have w (v : Letter) :
      36+24*(if (restrictList L i v).length=41 then 1 else 0)≤
        6*C (restrictList L i v) 0+4*C (restrictList L i v) 1+3*C (restrictList L i v) 2 := by
    have r := restrict_double h i v
    split
    · rename_i m; have := minimum_ranks r m; omega
    have := (Petrel.five r).1; omega
  have := w 0; have := w 1; have := w 2
  rw [(via_faces L i).2]
  unfold many faceSum; omega

def bounds (e h r : Nat) : Prop :=
  3≤e ∧ 36+12*r≤3*h+4*e ∧ 25+8*r≤2*h+3*e ∧
    10+4*r≤h+e ∧ (h+e=10+4*r → e=6)

theorem integral {e h r : Nat} (d : 3≤e) (l : 54+24*r≤5*e+6*h)
    (u : e≤5 → 58+24*r≤5*e+6*h) : bounds e h r := by
  unfold bounds
  by_cases x : e≤5
  · have := u x
    rcases (show e=3 ∨ e=4 ∨ e=5 by omega) with a|a|a <;> omega
  omega

/-- No hypothesis on the total size, number of triples or number of marks. -/
theorem degrees (h : Double L) (A : C L 0=2) (B : C L 1=0) (K : C L 2=14)
    (i : I) : bounds (nPair L i 2) (nPair L i 3) (many L i) := by
  have u := empty_lines B i
  have := (Caracara.vertex h i).1
  have w := all_cuts h i
  unfold costN at w
  apply integral (by omega) (by omega)
  intro q
  have r := improved h A B q
  unfold costN at r; omega

theorem each (h : Double L) (A : C L 0=2) (B : C L 1=0) (K : C L 2=14)
    (i : I) : bounds (nPair L i 2) (nPair L i 3) 0 := by
  have w := degrees h A B K i
  unfold bounds at *
  omega

theorem at_mark (h : Double L) (A : C L 0=2) (B : C L 1=0) (K : C L 2=14)
    (f : Frame L s u a b c t j) : bounds (nPair L s 2) (nPair L s 3) 1 := by
  have w := degrees h A B K s
  have l : 1≤many L s := by
    have m : (restrictList L s u).length=41 := f.minimum
    unfold many
    rcases three_letters u with rfl|rfl|rfl <;> rw [ite_eq_left m] <;> omega
  unfold bounds at *
  omega

end Ternary.Jacamar
