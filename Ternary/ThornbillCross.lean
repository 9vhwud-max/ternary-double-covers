import Ternary.ThornbillRear

/-! The six cross prices use only edge and triangle degrees. -/
namespace Ternary.Thornbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
def bothAt (i j : I) (k : Nat) (x : Box 6) :=
  if pairs x=k ∧ bit x i=1 ∧ bit x j=1 then 1 else 0
def edge (L : List (Box 6)) (i j : I) (k : Nat) := total L (bothAt i j k)

theorem two_bits (x : Box 6) (l : i≠j) : bit x i+bit x j≤pairs x := by
  have d : ∀ s a : I, s≠a → ∃ i : Fin 5, a=Violet.away s i := by decide +kernel
  obtain ⟨k,rfl⟩ := d i j l
  have p : pairs x=pairs (shrink x i)+bit x i := pairs_shrink x i
  have q := pairs_shrink (shrink x i) k
  rw [away_axis] at q
  unfold bit at *
  omega

def occ (k : Nat) (x : Box 6) := if pairs x=k then 1 else 0

theorem row_cross (x : Box 6) (l : i≠j) :
    twicePL (pairs x) (bit x i) (bit x j)=3*occ 0 x+2*occ 1 x+
    4*(Chough.bar i 1 x+Chough.bar j 1 x+Chough.bar i 2 x+Chough.bar j 2 x+
        bothAt i j 2 x+2*bothAt i j 3 x) := by
  have k := two_bits x l
  unfold twicePL Palmchat.fee pointLine occ Chough.bar bothAt
  rcases flag_alt x i with u|u <;> rcases flag_alt x j with v|v <;>
    simp only [u,v] at * <;> grind

theorem cross12 (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (l : i≠j) :
    12≤nPair L i 1+nPair L j 1+nPair L i 2+nPair L j 2+
      edge L i j 2+2*edge L i j 3 := by
  have e : cutPL L i j=3*C L 0+2*C L 1+
      4*(nPair L i 1+nPair L j 1+nPair L i 2+nPair L j 2+
        edge L i j 2+2*edge L i j 3) := by
    simp only [C,cutPL,nPair,edge,← total_scale,← total_plus]
    exact Sora.same (fun x _ => row_cross x l)
  obtain ⟨a,b,_⟩ := ranks78 h m p
  have := Groundjay.two_axes h l
  omega

end Ternary.Thornbill
