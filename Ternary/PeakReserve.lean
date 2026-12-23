import Ternary.PeakFaces

/-! The free-lift demand includes all three integer surpluses.
When two ordinary faces vanish, dual matching forces an extra unit
even though neither of the empty faces individually requires one. -/
namespace Ternary.Peak
open Lower Chart DawnMix HaloAxis HaloLiftAxis KiteCore KiteFace
set_option maxHeartbeats 3000000
variable {d : Nat} {A M : List (Box (d+1))}

def levy (k n : Nat) := if 0 < n ∧ n ≤ k then 1 else 0

def extraFace (m : Fin 3 → Nat) :=
  if m 0 + m 1 = 0 ∨ m 0 + m 2 = 0 ∨ m 1 + m 2 = 0 then 1 else 0

def fees (k : Nat) (m : Fin 3 → Nat) :=
  sum3 (fun j => levy k (m j)) + extraFace m

def lengths (A : List (Box (d+1))) (i : Fin (d+1)) :=
  fun j => (restrictList A i j).length

theorem axisLengths (A : List (Box (d+1))) (i : Fin (d+1)) :
    total A (flag i) + sum3 (lengths A i) = 2*A.length := by
  have t := NovaCover.lengths A i
  rw [LimeProfile.singles] at t
  exact t

theorem capAxis (A : List (Box (d+1))) (i : Fin (d+1)) :
    total A (flag i) ≤ A.length := by
  rw [←classLength];exact countCap A i

theorem capFace (A : List (Box (d+1))) (i : Fin (d+1)) (j : Fin 3) :
    lengths A i j ≤ A.length := by
  unfold lengths restrictList
  rw [List.length_map];apply List.length_filter_le

theorem emptyPerfect (h : Mixed A M) (i : Fin (d+1)) (v : Fin 3)
    (e : lengths A i v=0) (t : lengths M i v=2^d) : Perfect M i v := by
  have p := sliceMixed h i v
  rw [List.length_eq_zero_iff.mp e] at p
  refine ⟨fun x => ?_,t⟩
  have a := p x
  rw [show tally [] x=0 by rfl] at a
  omega

private theorem boost (h : Mixed A M) (i : Fin (d+1)) (k g : Nat)
    (nz : 0 < A.length) (size : A.length+M.length+g ≤ 2^(d+1))
    (range : 0 < g ∨ A.length ≤ k)
    (lo : ∀ j, 2^d + levy k (lengths A i j) ≤ lengths A i j+lengths M i j)
    (e : extraFace (lengths A i) = 1)
    (eq : ∀ j, 2^d + levy k (lengths A i j) = lengths A i j+lengths M i j) : False := by
  obtain ⟨v,w,ne,a,b⟩ : ∃ v w : Fin 3, v≠w ∧ lengths A i v=0 ∧ lengths A i w=0 := by
    unfold extraFace at e
    split at e
    · next p =>
      rcases p with p|p|p
      · exact ⟨0,1,by decide,by omega,by omega⟩
      · exact ⟨0,2,by decide,by omega,by omega⟩
      exact ⟨1,2,by decide,by omega,by omega⟩
    contradiction
  have m (j) (u : lengths A i j=0) : Perfect M i j := by
    apply emptyPerfect h i j u
    have t := eq j
    simpa [u,levy] using t.symm
  have z := twoFaces h ne (m v a) (m w b)
  have l := axisLengths A i
  have r := axisLengths M i
  have f := capAxis A i
  have y (j) : lengths A i j ≤ A.length := capFace A i j
  have := y 0;have := y 1;have := y 2
  have u := lo 0;have t := lo 1;have x := lo 2
  rw [Nat.pow_succ] at size
  unfold sum3 at l r
  have only : total A (flag i) = A.length := by
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
      rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl <;> omega
  have n : lengths A i 0 = A.length ∨ lengths A i 1 = A.length ∨
      lengths A i 2 = A.length := by
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
      rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl <;> omega
  have c : 0 < 2*g+levy k (lengths A i 0)+levy k (lengths A i 1)+levy k (lengths A i 2) := by
    rcases range with q|q
    · omega
    rcases n with j|j|j <;> rw [j,show levy k A.length=1 by simp [levy,nz,q]] <;> omega
  omega

theorem reserve (h : Mixed A M) (i : Fin (d+1)) (k g : Nat)
    (nz : 0 < A.length) (size : A.length+M.length+g ≤ 2^(d+1))
    (range : 0 < g ∨ A.length ≤ k)
    (lo : ∀ j, 2^d + levy k (lengths A i j) ≤ lengths A i j+lengths M i j) :
    total M (flag i) + (total A (flag i)+2*g+fees k (lengths A i)) ≤ 2^d := by
  have b := boost h i k g nz size range lo
  have a := axisLengths A i
  have m := axisLengths M i
  rw [Nat.pow_succ] at size
  have u := lo 0;have t := lo 1;have x := lo 2
  simp only [fees,sum3] at a m ⊢
  by_cases p : extraFace (lengths A i) = 1
  · apply Nat.le_of_not_gt;intro no
    refine b p (fun j => ?_)
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega
  have either (r) : extraFace r=0 ∨ extraFace r=1 := by unfold extraFace;split <;> simp
  have z := (either _).resolve_right p
  omega

theorem freeDemand (h : Mixed A M) (i : Fin (d+1)) {w : Nat}
    (room : total M (flag i)+w ≤ 2^d) :
    2^d*w ≤ MintChain.freeBill A i ∧ 2^(d+1)*w ≤ CometCore.weight A := by
  have e := Nat.mul_le_mul_left (2^d) room
  rw [Nat.mul_add] at e
  have t := KiteCore.starPrice h i
  have r := LimeCore.twiceStar (EmberLift.twice h) i
  unfold MintChain.freeBill KiteFace.star
  rw [Nat.pow_succ,Nat.mul_right_comm]
  omega

theorem bill (h : Mixed A M) (i : Fin (d+1)) {w : Nat}
    (room : total M (flag i)+w ≤ 2^d) (j : Fin 3) :
    2^d*w ≤ NovaCover.weight (singles A i) + 2^d*(hue A i j).length := by
  have t := NovaAxis.letter h i j
  have u := Nat.mul_le_mul_left (2^d) room
  rw [Nat.mul_add] at t u
  omega

theorem adverse (h : Mixed A M) (i : Fin (d+1)) {w : Nat}
    (room : total M (flag i)+w ≤ 2^d)
    (size : total A (flag i) ≤ 17) :
    ∃ b, 3*b+total A (flag i) ≤ A.length ∧
      (∀ j, 2*b ≤ lengths A i j) ∧
      16*w ≤ OpalBase.cardRate (total A (flag i))+16*b := by
  obtain ⟨v,t,u⟩ := Nova.profile A.length (total A (flag i)) (fun j => (hue A i j).length)
    (amount A i) (lengths A i) (LimeProfile.balance A i) (axisLengths A i) (classLength A i)
  have y := bill h i room v
  have p := OpalBase.rate (LimeFree.evenSingles (A:=A) (fun x => by have := h x;omega) i)
    (by rw [LimeProfile.singles];exact size)
  rw [LimeProfile.singles] at p
  refine ⟨(hue A i v).length,t,u,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 16,Nat.mul_left_comm (2^d) 16]
  omega

end Ternary.Peak
