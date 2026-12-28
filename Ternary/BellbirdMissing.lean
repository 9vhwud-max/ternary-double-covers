import Ternary.PuffbirdIsolated

/-! One omission shared by two minimum planes. -/
namespace Ternary.Bellbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

/-- Two minimum letters with no common-role assumption. -/
def Twin (L : List (Box 6)) (s : I) (α : Letter) :=
  ∀ u, u≠α → Violet.Minimum L s u

theorem third_size (h : Double L) (m : L.length=78) (d : Twin L s α) :
    42≤atLetter L s α := by
  apply unmarked h
  intro e
  apply Grouse.no_full h m (s:=s)
  intro l
  by_cases k : l=α
  · rwa [k]
  exact d l k

/-- A direction missed by both pairs of J positions is not
the singleton of any rank-five parent. -/
theorem missing (h : Double L) (d : Twin L s α) :
    ∃ i, s≠i ∧ nGap L i 5=0 := by
  obtain ⟨u,v,q,r,g⟩ := Sora.other α
  obtain ⟨a,b,c,t,j,f⟩ := frame_of_minimum h (d u q)
  obtain ⟨a',b',c',l,r',z⟩ := frame_of_minimum h (d v r)
  obtain ⟨sa,sb,sc,_,_,ab,ac,at',aj,bc,bt,bj,ct,cj,_,_⟩ := f.sep
  obtain ⟨i,mem,x,y⟩ := nonjoint (l:=l) (r:=r') ab ac bc
  have e : s≠i ∧ i≠t ∧ i≠j := by
    rcases mem with rfl|rfl|rfl
    · exact ⟨sa,at',aj⟩
    · exact ⟨sb,bt,bj⟩
    exact ⟨sc,ct,cj⟩
  refine ⟨i,e.1,Chickadee.no_gap ?_⟩
  intro o p k
  rcases flag_alt o i with n|n
  · have w := other_four f k e.1 n
    rcases (split_hits o s g).2 w with b|b
    · exact False.elim ((located f p b (by omega) e.1 n).elim e.2.1 e.2.2)
    exact False.elim ((located z p b (by omega) e.1 n).elim x y)
  exact n

def outsideRank (s : I) (x : Box 6) := pairs x-bit x s
def width (L : List (Box 6)) (s : I) := total L (outsideRank s)

theorem width_eq (L : List (Box 6)) (s : I) :
    width L s + depth L s + 5*L.length = Skylark.W L := by
  rw [depth_eq,← total_const L 5]
  unfold width Skylark.W
  rw [← total_plus,← total_plus]
  apply Sora.same; intro x _
  have e : pairs x=pairs (shrink x s)+bit x s := pairs_shrink x s
  unfold outsideRank
  omega

end Ternary.Bellbird
