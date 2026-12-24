import Ternary.WillowSide

/-! A sharp threshold with one section left uncontrolled. -/
namespace Ternary.Willow
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t : I} {v w : Letter}

/-- Two minimum sections in one direction, not necessarily three. -/
def Twice (L : List (Box 6)) (s : I) :=
  ∃ v w, v ≠ w ∧ Violet.Minimum L s v ∧ Violet.Minimum L s w

theorem twice_iff : Twice L s ↔ 2 ≤ many L s := by
  constructor
  · rintro ⟨x,y,ne,k,l⟩
    unfold Violet.Minimum at k l
    unfold many
    rcases three_letters x with rfl|rfl|rfl <;> rcases three_letters y with rfl|rfl|rfl <;>
      try contradiction
    all_goals simp [k,l] <;> omega
  intro a
  unfold many at a
  by_cases z : (restrictList L s 0).length=41
  · by_cases w : (restrictList L s 1).length=41
    · exact ⟨0,1,by decide,z,w⟩
    simp only [z,w,ite_false,ite_true] at a
    exact ⟨0,2,by decide,z,by unfold Violet.Minimum; split at a <;> omega⟩
  simp only [z,ite_false] at a
  refine ⟨1,2,by decide,?_⟩
  unfold Violet.Minimum
  split at a <;> split at a <;> exact ⟨by omega,by omega⟩

theorem sync_two (h : Double L) (x : Full L s) (y : Violet.Minimum L t v)
    (z : Violet.Minimum L t w) (ne : s ≠ t) :
    ∃ q, (∀ u, Place L s u t q) ∧ Place L t v s q ∧ Place L t w s q := by
  obtain ⟨q,a⟩ := linked h (x 0) ne
  have b := reverse h y ne.symm a
  exact ⟨q,fun u => reverse h (x u) ne (b.link h),b,reverse h z ne.symm a⟩

/-- Five minimum sections among the six on two distinct directions already
suffice for 81. No condition is imposed on the sixth section. -/
theorem five_of_six (h : Double L) (hs : Full L s) (ht : Twice L t) (st : s≠t) :
    81 ≤ L.length := by
  obtain ⟨v,w,ne,d,e⟩ := ht
  obtain ⟨q,p,x,y⟩ := sync_two h hs d e st
  cases q with
  | hub => exact False.elim (two_center h ne st d e p)
  | side b c => have := joint_side h ne p x y; omega
  | main j => exact joint_main h ne hs st p x y

theorem two_axes (h : Double L) (st : s≠t) (n : 5 ≤ many L s + many L t) :
    81 ≤ L.length := by
  obtain ⟨x,a,_⟩ := count_axis L s
  obtain ⟨y,b,_⟩ := count_axis L t
  by_cases s3 : many L s=3
  · exact five_of_six h (a s3) (twice_iff.mpr (by omega)) st
  exact five_of_six h (b (by omega)) (twice_iff.mpr (by omega)) st.symm

theorem sharp :
    (∀ A : List (Box 6), Double A → ∀ s t, s≠t → 5 ≤ many A s + many A t → 81 ≤ A.length) ∧
    ∃ A : List (Box 6), Double A ∧ A.length=81 ∧
      ∃ s t, s≠t ∧ 5 ≤ many A s + many A t := by
  refine ⟨fun _ h _ _ ne n => two_axes h ne n,example81,example_exact,example_full.1,
    3,4,by decide,?_⟩
  have h (i : I) (w : Full example81 i) : many example81 i=3 := by
    have a := w 0; have b := w 1; have c := w 2
    unfold Violet.Minimum at a b c
    simp [many,a,b,c]
  rw [h 3 example_full.2.1,h 4 example_full.2.2.1]
  decide

end Ternary.Willow
