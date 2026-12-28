import Ternary.KingbirdEdges

/-! Axis and cross prices for the low profile, independent of the marks. -/
namespace Ternary.Kingbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem other_pair (L : List (Box 6)) (i : I) (h : j≠k₀) :
    Xij L i j+Xij L i k₀≤nPair L i 2 := by
  rw [two_deg]
  let f := Xij L i
  have n := sumI_mono (fun t => show f j * (if t=j then 1 else 0) +
      f k₀ * (if t=k₀ then 1 else 0) ≤ f t by
    by_cases b : t=j
    · simp [b,h]
    by_cases c : t=k₀
    · simp [c,h.symm]
    simp [b,c])
  rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,sumI_delta,Nat.mul_one,Nat.mul_one] at n
  exact n

structure Profile (L : List (Box 6)) : Prop where
  cov : Double L
  point : C L 0=0
  lines : C L 1=3
  edges : C L 2=11
  triples : C L 3=24

theorem prof (D : Hinge) (m : D.L.length=78) : Profile D.L := by
  obtain ⟨x,y,z,w,_⟩ := D.histogram m
  exact ⟨D.cov,x,y,z,w⟩

theorem Profile.basic (r : Profile L) (i : I) :
    3≤nPair L i 1+nPair L i 2 ∧
    81≤8*nPair L i 1+11*nPair L i 2+6*nPair L i 3 := by
  obtain ⟨h,a,b,c,d⟩ := r
  obtain ⟨x,y,_⟩ := face_low h i
  have := halves L i 0; have := halves L i 1; have := halves L i 2
  have t₀ : faceSum L i 0=nGap L i 0+2*nPair L i 1 := Chough.transfer L i 0
  have t₁ : faceSum L i 1=nGap L i 1+2*nPair L i 2 := Chough.transfer L i 1
  have t₂ : faceSum L i 2=nGap L i 2+2*nPair L i 3 := Chough.transfer L i 2
  omega

theorem Profile.cross (r : Profile L) (l : i≠j) :
    12≤nPair L i 1+nPair L j 1+nPair L i 2+nPair L j 2+
      Xij L i j+2*Thornbill.edge L i j 3 := by
  have e : cutPL L i j=3*C L 0+2*C L 1+
      4*(nPair L i 1+nPair L j 1+nPair L i 2+nPair L j 2+
        Thornbill.edge L i j 2+2*Thornbill.edge L i j 3) := by
    simp only [C,cutPL,nPair,Thornbill.edge,← total_scale,← total_plus]
    exact Sora.same (fun x _ => row_cross x l)
  obtain ⟨h,a,b,_⟩ := r
  rw [edge_eq L l] at e
  have := Groundjay.two_axes h l
  omega

end Ternary.Kingbird
