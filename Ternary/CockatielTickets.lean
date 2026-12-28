import Ternary.CockatielEdges

/-! At most two front lines. Count only edges on the two marked axes. -/
namespace Ternary.Cockatiel
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem tickets (h : Double L) (m : L.length=78) (z : sumI (many L)=2)
    (f : Frame L s u a b c t j) (g : Frame L t v d e i s j) :
    head L s t j≤2 ∧
    (head L s t j=2 → C L 2=8 ∧ span L s a b c+span L t a b c+span L j a b c≤4) ∧
    (C L 2=10 → head L s t j=0 ∧ span L s a b c+span L t a b c+span L j a b c≤3) := by
  have y : Kookaburra.price L≤514 := by
    have := Caracara.weight h m f.sep
    have := remaining_marks h m
    unfold Kookaburra.price; omega
  have p := reorder f.sep
  have t₀ : 324≤scaleR L a b c := (Caracara.demand h p).1
  have := Kookaburra.next_id L p
  have := (tallies L a b c).2.2
  have := blend L p
  have := centre_rate h a; have := centre_rate h b; have := centre_rate h c
  have := mix502 h f g
  have := low_counts h m f g
  have := readout L p
  have ⟨A,B,C₀⟩ := five_lines h m z
  have w : head L s t j≠1 := by
    have := Xi_no_one h A s; have := Xi_no_one h A t; have := Xi_no_one h A j
    unfold head; omega
  omega

def plane (k r j : Nat) := if r=1 ∧ j=0 ∧ (k=1 ∨ k=2) then 1 else 0

def loadQ (L : List (Box 6)) (s t j : I) :=
  total L (fun x => plane (pairs x) (back s t j x) (bit x j))

set_option synthInstance.maxSize 8192 in
theorem gate : ∀ S T J A B C : Fin 2,
    let r := A.val+B.val+C.val
    let k := S.val+T.val+J.val+A.val+B.val+C.val
    let p (i : Fin 2) := mark2 2 i A k+mark2 2 i B k+mark2 2 i C k
    plane k r J=has 1 A k+has 1 B k+has 1 C k+p S+p T := by decide +kernel

theorem ledger (L : List (Box 6)) (f : Frame L s u a b c t j) :
    loadQ L s t j=Xi L a+Xi L b+Xi L c+span L s a b c+span L t a b c := by
  have z := reorder f.sep
  have u (x : Box 6) (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  obtain ⟨_,_,sa,sb,sc,_,ta,tb,tc,_⟩ := id z
  unfold span
  rw [←edge_eq L sa,←edge_eq L sb,←edge_eq L sc,←edge_eq L ta,←edge_eq L tb,←edge_eq L tc]
  simp only [←one_deg,loadQ,nPair,Thornbill.edge,←total_plus]
  apply Sora.same; intro x _
  simp only [Chough.bar,bothAt,z.mass x,J_back f]
  exact gate ⟨_,u x s⟩ ⟨_,u x t⟩ ⟨_,u x j⟩ ⟨_,u x a⟩ ⟨_,u x b⟩ ⟨_,u x c⟩

end Ternary.Cockatiel
