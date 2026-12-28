import Ternary.PrionbirdRanks

/-! The parity reserve fixes every positive edge multiplicity. -/
namespace Ternary.Kingbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- At the first odd defect every nonzero edge costs exactly three or four. -/
theorem dichotomy (h : Double L) (a : C L 0=0) (b : C L 1=3)
    (c : C L 2=11) (i j : I) :
    Xij L i j=0 ∨ Xij L i j=3 ∨ Xij L i j=4 := by
  by_cases l : i=j
  · simp [Xij,l]
  obtain ⟨s,f,q⟩ := Birch.charge h a b
  have z := Quill.reserve q l
  obtain ⟨n,r⟩ := Quill.parity q
  have v := q.budget i j
  have u (i j : I) : pick s f i j≤1 := by unfold pick; grind
  have := u i j
  have := u j i
  unfold loss Birch.bill spill at z
  unfold Birch.bill spill at v
  omega

theorem one_deg (L : List (Box 6)) (i : I) : nPair L i 1=Xi L i := by
  unfold nPair Xi
  apply congrArg (total L); funext x
  change Chough.bar i 1 x = if pairs x=1 then bit x i else 0
  rcases flag_alt x i with h|h <;> simp [Chough.bar,h]

theorem edge_eq (L : List (Box 6)) (d : i≠j) :
    Thornbill.edge L i j 2=Xij L i j := by
  unfold Thornbill.edge Xij
  simp only [d,ite_false]
  apply congrArg (total L); funext x
  change bothAt i j 2 x = if pairs x=2 then bit x i*bit x j else 0
  rcases flag_alt x i with h|h <;> rcases flag_alt x j with y|y <;> simp [bothAt,h,y]
theorem two_deg (L : List (Box 6)) (i : I) : nPair L i 2=Zinc.deg L i := by
  unfold nPair Zinc.deg
  rw [deg2]
  apply congrArg (total L); funext x
  change Chough.bar i 2 x = if pairs x=2 then bit x i else 0
  rcases flag_alt x i with h|h <;> simp [Chough.bar,h]

theorem pair_sum (L : List (Box 6)) (e : Six s t j a b c) :
    nPair L s 2+nPair L t 2+nPair L j 2+nPair L a 2+nPair L b 2+
    nPair L c 2=2*C L 2 := by
  simp only [two_deg]
  have h : sumI (Zinc.deg L)=2*C L 2 := sum_Xij L
  rw [e.sum] at h
  exact h

end Ternary.Kingbird
