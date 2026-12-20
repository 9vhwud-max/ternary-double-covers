import Ternary.ForkPriceMain

/-! Physical mass gained on replacing the leading star by a letter
in the 183-box completion. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat}

private theorem letters (s : Side) (L : List (Box d)) (x : Window d) (v : Fin 3) :
    count (slab s L) (some v,x) = s.hit v * count L x := by
  induction L with
  | nil => exact (Nat.mul_zero _).symm
  | cons b M ih =>
    change (s.hit v * vol x b) % 2 + count (slab s M) (some v,x) =
      s.hit v * (oddHit x b + count M x)
    have bit : s.hit v = 0 ∨ s.hit v = 1 := by
      clear ih
      cases s <;> rename_i u <;> revert u v <;> decide
    rw [ih]
    rcases bit with z|z <;> simp [z,oddHit]

private theorem append_count (A B : List (Box d)) (x : Window d) :
    count (A++B) x = count A x + count B x := by simp [count,total]

theorem letter_mass (L : List (Box d)) (x : Window d) (v : Fin 3) :
    count (completion L) (some v,x) =
      count L x + 2*count (Wheel.fill (blank L)) x := by
  unfold completion
  erw [append_count,append_count,append_count,append_count,letters,letters,letters,letters,letters]
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
    simp [Side.hit] <;> omega

theorem letter_ge (x : Window 5) (v : Fin 3) : count B x ≤ count realCover (some v,x) := by
  rw [realCover,letter_mass]
  exact Nat.le_add_right _ _

private theorem atLetter (x : Window d) (e : ∀ i, axis x i ≠ none) :
    ∃ p : Point d, pointWindow p = x := by
  induction d with
  | zero => exact ⟨(),rfl⟩
  | succ n ih =>
    rcases x with ⟨_|v,y⟩
    · exact False.elim (e 0 rfl)
    obtain ⟨p,rfl⟩ := ih y (fun i => e i.succ)
    exact ⟨(v,p),rfl⟩

theorem letter_exact (x : Window 5) (v : Fin 3) (e : ∀ i, axis x i ≠ none) :
    count realCover (some v,x) = 2 := by
  obtain ⟨p,rfl⟩ := atLetter x e
  change count realCover (pointWindow (n:=6) (v,p)) = 2
  exact (point_count realCover (v,p)).trans (realDouble _)

private def lettersOnly (x : Window 5) : Bool :=
  ((axis x 0).isSome && (axis x 1).isSome && (axis x 2).isSome &&
   (axis x 3).isSome && (axis x 4).isSome)

private theorem letters_iff (x : Window 5) :
    lettersOnly x = true ↔ ∀ i, axis x i ≠ none := by
  have t (u : Cut) : u.isSome = true ↔ u ≠ none := by cases u <;> simp
  simp only [lettersOnly,Bool.and_eq_true,t]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩ i
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> assumption
  exact fun h => ⟨⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩,h 4⟩

set_option maxHeartbeats 2000000 in
private theorem table18 :
    census 1 1 (mask (fun x => U x && mainPart x && !P x && lettersOnly x)) = 18 := by
  decide +kernel

theorem eighteen :
    18 ≤ census 1 1 (fun x : Window 5 => region (none,x) *
      (if count B x = 0 ∧ (∀ i, axis x i ≠ none) then 1 else 0)) := by
  rw [←table18]
  apply census_mono; intro x
  by_cases a : U x = true
  · by_cases b : mainPart x = true
    · by_cases c : P x = true
      · simp [mask,c]
      by_cases g : lettersOnly x = true
      · have z : count B x = 0 := by simp [count_eq,fast,mask,c]
        have r : region (none,x) = 1 := by simp [region,mask,a,b]
        rw [ite_eq_left (And.intro z ((letters_iff x).mp g)),r]
        simp [mask,a,b,c,g]
      simp [mask,g]
    simp [mask,b]
  simp [mask,a]

end Ternary.Active.Refine.Foot.Mixed
