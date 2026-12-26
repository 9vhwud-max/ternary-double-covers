import Ternary.HoopoeRich

/-! Point exemptions and a specified one-star direction. -/
namespace Ternary.Hoopoe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

def Paid (A M : List (Box d)) (w : Window d) :=
  1 ≤ NovaCover.mark A w + Active.count M w

def HasStar (w : Window d) := ∃ j, axis w j=none

def CheckAt (A M : List (Box d)) (e : Nat) :=
  ∀ w, e=0 ∨ HasStar w → Paid A M w

/-- Omit the point tests and the one-star tests in direction i. -/
def Spare (A M : List (Box d)) (i : Fin d) :=
  ∀ w, (∃ j, j≠i ∧ axis w j=none) → Paid A M w

def Enough (A M : List (Box d)) (e : Nat) :=
  2^d+live A ≤ A.length+M.length+e

structure Level (d : Nat) : Prop where
  basic : ∀ A M : List (Box d), FlareCut.Balanced A → Narrow A →
    ∀ e, e≤1 → CheckAt A M e → Enough A M e
  saved : ∀ A M : List (Box d), FlareCut.Balanced A → Narrow A →
    ∀ i, Thin A i → Spare A M i → Enough A M 2

theorem at_zero : Level 0 := by
  constructor
  · intro A M p _ e _ h
    have t := p ()
    change total A (fun _ => 1)%2=0 at t
    rw [total_const,Nat.one_mul] at t
    unfold Enough live
    by_cases z : A.length=0
    · by_cases f : e=0
      · have q := h () (.inl f)
        have n : M≠[] := by
          intro b
          rw [List.length_eq_zero_iff.mp z,b] at q
          simp [Paid,NovaCover.mark,Active.count,CometCore.bit] at q
        have := List.length_pos_iff.mpr n
        split <;> omega
      split <;> omega
    split <;> omega
  intro A M p _ i
  exact Fin.elim0 i

theorem fills_zero (h : Fills A M) : CheckAt A M 0 :=
  fun w _ => h w

theorem pay_fixed (L U : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) (x : Window d)
    (p : Paid L U (extendAt x i (some v))) :
    Paid (restrictList L i v) (restrictList U i v) x := by
  unfold Paid at *
  rw [NovaCover.fixedMark,NovaCover.fixedCount] at p
  exact p

theorem fixed_check {e : Nat} (h : CheckAt L U e) (i : Fin (d+1)) (v : Fin 3) :
    CheckAt (restrictList L i v) (restrictList U i v) e := by
  intro w hw
  apply pay_fixed
  apply h
  rcases hw with z|⟨j,x⟩
  · exact .inl z
  exact .inr ⟨old i j,(old_window w i _ j).trans x⟩

theorem fixed_spare {i : Fin (d+1)} (h : Spare L U i) (v : Fin 3) :
    CheckAt (restrictList L i v) (restrictList U i v) 1 := by
  intro w hw
  apply pay_fixed
  apply h
  rcases hw with z|⟨j,x⟩
  · contradiction
  exact ⟨old i j,old_ne i j,(old_window w i _ j).trans x⟩

end Ternary.Hoopoe
