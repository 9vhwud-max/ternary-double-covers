import Ternary.NettleSections

/-! Four cuts tested against the same array; renormalize using actual coordinate swaps. -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

def checkSection (A B : P3) :=
  screen (Xylem.mass A B) (add A B)

def compatible (x : P4) :=
  checkSection (l400 x) (l401 x) && checkSection (l410 x) (l411 x) &&
  checkSection (l420 x) (l421 x) && checkSection (l430 x) (l431 x)

def wide (x : P4) :=
  12 ≤ wt (l401 x) ∧ 12 ≤ wt (l411 x) ∧ 12 ≤ wt (l421 x) ∧ 12 ≤ wt (l431 x)

variable {L : List (Box 4)}

theorem wide_ok (h : Modular L) (m : L.length = 22) (bad : ¬Double L) :
    wide (table L) := by
  have minB (i : Fin 4) : 12 ≤ wt (part L i true) := by
    have fc := min_width h bad i
    rw [Xylem.mass,wt_add,wt_add] at fc
    have sz : wt (part L i false) + wt (part L i true) = 22 := by
      rw [← m,← mass_table]
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
      · change wt (l400 (table L)) + wt (l401 (table L)) = mass4 (table L)
        simp only [l400,l401,wt,c30,c31,c32,c33,mass4,c40,c41,c42,c43,c44]
        ac_rfl
      · change wt (l410 (table L)) + wt (l411 (table L)) = mass4 (table L)
        simp only [l410,l411,wt,c30,c31,c32,c33,mass4,c40,c41,c42,c43,c44]
        ac_rfl
      · change wt (l420 (table L)) + wt (l421 (table L)) = mass4 (table L)
        simp only [l420,l421,wt,c30,c31,c32,c33,mass4,c40,c41,c42,c43,c44]
        ac_rfl
      · change wt (l430 (table L)) + wt (l431 (table L)) = mass4 (table L)
        simp only [l430,l431,wt,c30,c31,c32,c33,mass4,c40,c41,c42,c43,c44]
        ac_rfl
    omega
  exact ⟨minB 0,minB 1,minB 2,minB 3⟩

theorem check_ok (h : Modular L) : compatible (table L) = true := by
  have e (i : Fin 4) : checkSection (part L i false) (part L i true) = true :=
    (bundle h i).screen_ok
  simp only [compatible,Bool.and_eq_true]
  exact ⟨⟨⟨e 0,e 1⟩,e 2⟩,e 3⟩

def Problem (L : List (Box 4)) := Modular L ∧ L.length=22

theorem reorder (goal : P4 → Prop)
    (sorted : ∀ L, Problem L → ordered (table L) = true → goal (table L))
    (sw0 : ∀ x, goal (swap0 x) → goal x)
    (sw1 : ∀ x, goal (swap1 x) → goal x)
    (sw2 : ∀ x, goal (swap2 x) → goal x) :
    ∀ L, Problem L → goal (table L) := by
  intro L
  suffices ∀ n : Nat, ∀ A, potential (table A) = n → Problem A → goal (table A) from
    this _ L rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A eq h
    by_cases h0 : potential (table A) ≤ potential (swap0 (table A))
    case neg =>
      obtain ⟨B,c,m,q⟩ := realize0 h.1
      apply sw0
      rw [← q]
      exact ih _ (by rw [q,← eq]; omega) B rfl ⟨c,m.trans h.2⟩
    by_cases h1 : potential (table A) ≤ potential (swap1 (table A))
    case neg =>
      obtain ⟨B,c,m,q⟩ := realize1 h.1
      apply sw1
      rw [← q]
      exact ih _ (by rw [q,← eq]; omega) B rfl ⟨c,m.trans h.2⟩
    by_cases h2 : potential (table A) ≤ potential (swap2 (table A))
    case neg =>
      obtain ⟨B,c,m,q⟩ := realize2 h.1
      apply sw2
      rw [← q]
      exact ih _ (by rw [q,← eq]; omega) B rfl ⟨c,m.trans h.2⟩
    exact sorted A h (Xylem.normalized _ ((mass_table A).trans h.2) h0 h1 h2)


end Ternary.Nettle
