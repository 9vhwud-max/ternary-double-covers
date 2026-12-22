import Ternary.MintWindow
import Ternary.MintEntropyEnergy

/-! Two remaining finite questions, with unit deficit already forced. -/
namespace Ternary.Mint
open Lower Chart CometCore HaloAxis DawnMix

def FloorThrough (s : Nat) : Prop :=
  ∀ D, ∀ A M : List (Box D), Mixed A M → A.length ≤ s → 2^D ≤ A.length+M.length

def Test (D s m : Nat) : Prop :=
  ¬ ∃ A M : List (Box D), Mixed A M ∧ A.length=s ∧ M.length=m

theorem throughTwelve : FloorThrough 12 :=
  fun _ _ _ h s => twelveFloor h s

theorem finite {a b : Nat} (limit : a ≤ 14) (size : a ≤ b+2) :
    FloorThrough a ↔
      ∀ A M : List (Box b), Mixed A M → A.length ≤ a → 2^b ≤ A.length+M.length := by
  constructor
  · intro h;exact h _
  intro p D A M h s
  have high {d : Nat} (r : b ≤ d) (B N : List (Box d)) (u : Mixed B N)
      (z : B.length ≤ a) : 2^d ≤ B.length+N.length := by
    induction d with
    | zero =>
      have e : b=0 := by omega
      subst b;exact p B N u z
    | succ d ih =>
      by_cases eq : b=d+1
      · subst b;exact p B N u z
      apply Nat.le_of_not_gt;intro bad
      obtain ⟨i,v,t⟩ := reduce u (by omega) bad (by omega)
      have y : (restrictList B i v).length ≤ B.length := by
        unfold restrictList;rw [List.length_map];apply List.length_filter_le
      exact Nat.not_lt_of_ge (ih (by omega) _ _ (sliceMixed u i v) (by omega)) t
  suffices ∀ k : Nat, b ≤ D+k → 2^D ≤ A.length+M.length from this b (by omega)
  intro k
  induction k generalizing D with
  | zero => intro z;exact high z A M h s
  | succ k ih =>
    intro z
    obtain ⟨B,N,u,v,w⟩ := Lime.raise h
    have e := ih (D:=D+1) (A:=B) (M:=N) u (by omega) (by omega)
    rw [Nat.pow_succ] at e;omega

theorem testThirteen : FloorThrough 13 ↔ Test 11 13 2034 := by
  constructor
  · rintro p ⟨A,M,h,a,m⟩
    have := p 11 A M h (by omega);omega
  intro no
  apply (finite (b:=11) (by decide) (by decide)).mpr
  intro A M h s
  apply Nat.le_of_not_gt;intro bad
  have z := unitGap h (by omega) bad
  exact no ⟨A,M,h,by omega,by omega⟩

theorem testFourteen : FloorThrough 14 ↔ Test 11 13 2034 ∧ Test 12 14 4081 := by
  constructor
  · intro p
    refine ⟨testThirteen.mp (fun d A M h k => p d A M h (by omega)),?_⟩
    rintro ⟨A,M,h,a,m⟩
    have := p 12 A M h (by omega);omega
  rintro ⟨lo,no⟩
  apply (finite (b:=12) (by decide) (by decide)).mpr
  intro A M h s
  apply Nat.le_of_not_gt;intro bad
  have a : A.length = 14 := by
    have : ¬A.length ≤ 13 := fun k => Nat.not_lt_of_ge (testThirteen.mpr lo _ A M h k) bad
    omega
  have := unitGap h s bad
  exact no ⟨A,M,h,a,by omega⟩

end Ternary.Mint
