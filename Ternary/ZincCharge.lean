import Ternary.ZincHall
import Ternary.YarrowNine

/-! Remove equality for the leading three-term section price, without
bounding the total number of boxes. -/
namespace Ternary.Zinc
open Lower Chart Joint Wren Yarrow
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096

/-- Unlike a test at the minimum, this applies to every size. -/
theorem rank_gap {L : List (Box 5)} (h : Double L) (a : C L 0 = 0) (b : C L 1 = 3) :
    52 ≤ 3*C L 2 + 2*C L 3 := by
  have v := Xylem.vol5 h
  have := (Yarrow.sparse h (by decide)).1 a b
  have := lift_three h
  apply Nat.le_of_not_gt
  intro e
  by_cases y : C L 2 = 8
  · have := Joint.five_gap h a b y
    omega
  obtain ⟨s,u⟩ := lock h a b (by omega)
  exact no_lock u (by omega)

def Exceptional (A : List (Box 5)) : Prop :=
  A.length = 41 ∧ C A 0 = 0 ∧ C A 1 = 3 ∧
    ((C A 2 = 8 ∧ (C A 3=14 ∨ C A 3=16 ∨ C A 3=18)) ∨
      (C A 2 = 10 ∧ (C A 3=11 ∨ C A 3=13)))

theorem five_left {A : List (Box 5)} (h : Double A) (v : Poor A) : Exceptional A := by
  have := rank_gap h v.2.1 v.2.2.1
  unfold Poor Seven at v
  unfold Exceptional
  omega

theorem necessary {L : List (Box 6)} (h : Double L) (m : L.length = 76) :
    ∃ i v, Exceptional (restrictList L i v) := by
  obtain ⟨i,v,g⟩ := Yarrow.necessary h m
  exact ⟨i,v,five_left (restrict_double h i v) g⟩

theorem six_if (no : ∀ A : List (Box 5), Double A → ¬Exceptional A)
    {L : List (Box 6)} (h : Double L) : 77 ≤ L.length :=
  Yarrow.six_if (fun A a p => no A a (five_left a p)) h

theorem nine_if (no : ∀ A : List (Box 5), Double A → ¬Exceptional A)
    {L : List (Box 9)} (h : Double L) : 493 ≤ L.length :=
  Yarrow.to_nine (fun _ => six_if no) h

end Ternary.Zinc
