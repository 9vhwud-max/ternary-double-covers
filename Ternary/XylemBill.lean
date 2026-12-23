import Ternary.XylemBridge

/-! A cheap bound before the table test.  The first two rows cost
11 or 12 in the tightest two cases; all other cases cost at least 35. -/
namespace Ternary.Xylem
open Lower Chart Support Wren
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

def need (r x y z : Nat) : Nat :=
  if r = 0 ∧ x+y+z = 9 ∧ x%3=0 ∧ y%3=0 ∧ z%3=0 then 11
  else if x%3≠1 ∧ y%3≠1 ∧ z%3≠1 ∧
      ((r=0 ∧ x+y+z ≤ 13) ∨ ((r=2 ∨ r=6) ∧ x+y+z ≤ 8)) then 12
  else 13

def need3 (x : P3) := need (c30 x) x.1.1.2 x.1.2.1 x.2.1.1

private theorem quick :
    small11.all (fun x => small11.all (fun y =>
      small11.all (fun z => decide (need3 (add (add x y) z) ≤ 11)) &&
      small12.all (fun z => decide (need3 (add (add x y) z) ≤ 12)))) = true := by
  decide +kernel

theorem Row.cheap {u v x y z} (h : Row u v x y z) : 22 + need3 u ≤ wt u := by
  obtain ⟨i,j,k,f,b,c⟩ := h.sorted
  have sz := f.size
  have fl := f.p.floor
  by_cases p : 35 ≤ wt u
  · have bound : need3 u ≤ 13 := by unfold need3 need; split <;> first | decide | split <;> decide
    omega
  have q := List.all_eq_true.mp (List.all_eq_true.mp quick i (f.p.opt (by omega)))
    j (f.q.opt (by omega))
  simp only [Bool.and_eq_true] at q
  rw [f.total] at sz p ⊢
  by_cases e : wt k = 11
  · have := of_decide_eq_true (List.all_eq_true.mp q.1 k (f.r.opt e))
    omega
  have := of_decide_eq_true (List.all_eq_true.mp q.2 k (f.r.near (by omega)))
  omega

def short (a b c d e f g h : Nat) :=
  need (a + (b + b)) (c + (d + d)) (e + (f + f)) (g + (h + h))

def spare (a b c d e f g h : Nat) :=
  decide (6 ≤ a + 2*b + 2*(room a b c d + (room a b e f + room a b g h)))

def pillar (a b c d e f g h : Nat) :=
  decide (¬(a ≤ 2 ∧ b = 0 ∧ ((c=0 ∧ d=1) ∨ (e=0 ∧ f=1) ∨ (g=0 ∧ h=1))))

def admissible (a b c d e f g h : Nat) :=
  pillar a b c d e f g h && spare a b c d e f g h

def budget (A B : P3) (z : Nat) :=
  short A.1.1.1 B.1.1.1 A.1.1.2 B.1.1.2 A.1.2.1 B.1.2.1 A.2.1.1 B.2.1.1 ≤ z

def present (A B : P3) :=
  admissible A.1.1.1 B.1.1.1 A.1.1.2 B.1.1.2 A.1.2.1 B.1.2.1 A.2.1.1 B.2.1.1

def scored (x : P4) :=
  present (l400 x) (l401 x) && present (l410 x) (l411 x) &&
  present (l420 x) (l421 x) && present (l430 x) (l431 x)

def paid (x : P4) : Prop :=
  budget (l400 x) (l401 x) (wt (l401 x)) ∧ budget (l410 x) (l411 x) (wt (l411 x)) ∧
  budget (l420 x) (l421 x) (wt (l421 x)) ∧ budget (l430 x) (l431 x) (wt (l431 x))

theorem pay {L : List (Box 4)} (h : Double L) (m : L.length = 22) : paid (table L) := by
  have size (i : Fin 4) : wt (part L i false) + wt (part L i true) = 22 := by
    rw [← m,← mass_table]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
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
  have ok (i : Fin 4) : budget (part L i false) (part L i true) (wt (part L i true)) := by
    have g := (axis_row h i).cheap
    unfold mass at g
    rw [wt_add,wt_add,← Nat.add_assoc, size i] at g
    exact Nat.le_of_add_le_add_left g
  exact ⟨ok 0,ok 1,ok 2,ok 3⟩

end Ternary.Xylem
