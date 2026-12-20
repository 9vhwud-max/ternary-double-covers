import Ternary.Active

/-! Window masses on low-dimensional fibres. -/
namespace Ternary.Active
open Lower Chart SupportCode
variable {d : Nat} {L : List (Box d)} {i j k : Fin d}

def count (L : List (Box d)) (c : Window d) := total L (oddHit c)
def clean (L : List (Box d)) (c : Window d) : Prop :=
  ∀ i, inactive L i ∨ axis c i ≠ none

theorem clean_count (h : Double L) (c : Window d) (hc : clean L c) :
    count L c % 4 = 2 := by
  have n (t) : term L c t % 2 = (0:Nat)%2 := by
    rcases hc t with e|e
    · unfold term; split
      · exact e _
      · rfl
    · simp [term,e]
  have s := mod_sum (g:=fun _ => 0) n
  rw [sumI_zero] at s
  have ht := carry_formula h c
  unfold carry at ht
  unfold count
  omega

def pointOf (b : Box d) (i : Fin d) : Cut :=
  match axis b i with
  | .one _ => none
  | .omitOne x => some (if x=0 then 1 else 0)

private theorem factor (c : Window d) (b : Box d) (i : Fin d) :
    ∃ t, ∀ u, vol (put c i u) b = overlap u (axis b i) * t := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨vol c.2 b.2, fun _ => rfl⟩
    | succ j =>
      obtain ⟨t, ht⟩ := ih c.2 b.2 j
      refine ⟨overlap c.1 b.1 * t, fun u => ?_⟩
      change overlap c.1 b.1 * vol (put c.2 j u) b.2 = overlap u (axis b.2 j) * _
      rw [ht, Nat.mul_left_comm]

private theorem on_box (c : Window d) (b : Box d) (i : Fin d) :
    allAt i (fun w => oddHit w b) c = 2 * oddHit (put c i (pointOf b i)) b ∧
      ∀ u, oddHit (put c i u) b ≤ oddHit (put c i (pointOf b i)) b := by
  obtain ⟨t,ht⟩ := factor c b i
  have hw : overlap (pointOf b i) (axis b i) = 1 := by
    unfold pointOf; cases axis b i with
    | one v | omitOne v => revert v; decide
  simp only [allAt,sum4,sum3,oddHit,ht,hw,Nat.one_mul]
  constructor
  · cases axis b i with
    | one v | omitOne v =>
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
        simp [overlap,Side.hit] <;> omega
  · intro u
    rcases overlap_cases u (axis b i) with e|e|e <;> rw [e] <;> omega

theorem on_line (h : Double L) (i : Fin d) (c : Window d) (u : Cut) :
    2 * count L (put c i u) ≤ allAt i (count L) c ∧ count L (put c i u) % 2 = 0 := by
  constructor
  · simp only [count,allAt,sum4,sum3,←total_plus,←total_scale]
    apply total_le; intro b _
    have hbox := (on_box c b i).1
    have := (on_box c b i).2 u
    simp only [allAt,sum4,sum3] at hbox; omega
  · have := carry_formula h (put c i u)
    unfold count; omega

theorem square_dvd (L : List (Box d)) (c : Window d) (hij : i ≠ j) :
    allAt i (allAt j (count L)) c % 4 = 0 := by
  have e (b : Box d) : allAt i (allAt j (fun w => oddHit w b)) c =
      4*oddHit (put (put c j (pointOf b j)) i (pointOf b i)) b := by
    have eh := (on_box (put c j (pointOf b j)) b i).1
    rw [allAt]
    simp only [(on_box _ b j).1,put_comm _ _ _ _ _ hij,sum4,sum3]
    simp only [allAt,sum4,sum3] at eh; omega
  induction L with
  | nil => simp [count,allAt,sum4,sum3]
  | cons b l ih =>
    have hb := e b
    simp only [count,allAt,sum4,sum3,total_cons] at ih hb ⊢
    omega

private theorem allAt_add (i : Fin d) (f g : Window d → Nat) :
    allAt i (fun w => f w + g w) = fun c => allAt i f c + allAt i g c := by
  funext c; simp only [allAt,sum4,sum3]; omega

theorem cube_dvd (L : List (Box d)) (c : Window d) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : allAt i (allAt j (allAt k (count L))) c % 8 = 0 := by
  have e (b : Box d) : allAt i (allAt j (allAt k (fun w => oddHit w b))) c =
      8*oddHit (put (put (put c k (pointOf b k)) j (pointOf b j)) i (pointOf b i)) b := by
    have box (i j : Fin d) (c : Window d) (hij : i ≠ j) :
        allAt i (allAt j (fun w => oddHit w b)) c =
        4*oddHit (put (put c j (pointOf b j)) i (pointOf b i)) b := by
      have eh := (on_box (put c j (pointOf b j)) b i).1
      rw [allAt]
      simp only [(on_box _ b j).1,put_comm _ _ _ _ _ hij,sum4,sum3]
      simp only [allAt,sum4,sum3] at eh; omega
    have eh := (on_box (put (put c k (pointOf b k)) j (pointOf b j)) b i).1
    rw [allAt]
    simp only [box j k _ hjk,put_comm _ _ _ _ _ hik,put_comm _ _ _ _ _ hij,sum4,sum3]
    simp only [allAt,sum4,sum3] at eh; omega
  induction L with
  | nil => simp [count,allAt,sum4,sum3]
  | cons b l ih =>
    have hb := e b
    rw [show count (b::l) = fun w => oddHit w b + count l w by funext; exact total_cons _ _ _,
      allAt_add,allAt_add,allAt_add]
    simp only [hb]
    omega

end Ternary.Active
