import Ternary.GooseDegrees

/-! Deleting the centre edge forces odd degree at a mark. -/
namespace Ternary.Goose
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- Any incident pair avoiding the marked letter is seen at each other
letter. An incident pair meeting that letter can only use the centre. -/
theorem project_edge (f : Frame L s u a b c t j) (n : u≠v) :
    nPair L s 2 ≤ Xij L s c+C (restrictList L s v) 1 := by
  obtain ⟨_,w,sc,_⟩ := f.sep
  rw [←edge_eq L sc,letter_total]
  simp only [nPair,Thornbill.edge,←total_plus]
  apply total_le; intro x p
  by_cases q : pairs x=2 ∧ bit x s=1
  · change Chough.bar s 2 x ≤ bothAt s c 2 x+ht x s v*(Chough.gap s 1 x+Chough.bar s 2 x)
    rcases hit_cases x s v with z|z
    · have y : ht x s u=1 := by
        have a := hit_sum x s
        have := hit_cases x s 0; have := hit_cases x s 1; have := hit_cases x s 2
        unfold sum3 at a
        rcases three_letters u with rfl|rfl|rfl <;> rcases three_letters v with rfl|rfl|rfl <;>
          first | contradiction | omega
      have g := Palmchat.accepts f p
      have e := f.sep.mass x
      rw [y,Nat.one_mul] at g
      have m : bit x c=1 := by unfold ban at g; split at g <;> omega
      simp [Chough.bar,bothAt,q.1,q.2,m]
    simp [z]; omega
  simp [Chough.bar,q]

theorem Sparse.odd (r : Sparse L) (f : Frame L s u a b c t j)
    (n : Xij L s c=0) :
    nPair L s 2=3 ∨ nPair L s 2=7 := by
  obtain ⟨v,w,o,p,q⟩ := Sora.other u
  have tr : sum3 (fun z => C (restrictList L s z) 1)=nGap L s 1+2*nPair L s 2 :=
    Chough.transfer L s 1
  rw [Sora.perm3 _ o p q,(Chough.listed r.cov f.minimum).2.1] at tr
  have := project_edge f o.symm
  have := project_edge f p.symm
  have := halves L s 1
  have := halves L s 0
  have y : C (restrictList L s v) 0≤nGap L s 0+nPair L s 1 := Chough.cap L s v 0
  have := r.lines; have := r.point
  have := vol5 (restrict_double r.cov s v)
  have := r.degree s
  omega

end Ternary.Goose
