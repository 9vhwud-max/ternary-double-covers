import Ternary.HeronGrid

/-! Actual occurrences give an omission list on each ternary grid. -/
namespace Ternary.Heron
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover

def omission : Side → Fin 3
  | .one z => z
  | .omitOne z => z

def label (b : Box d) : Row := fun n =>
  if h : n < d then omission (axis b ⟨n,h⟩) else 0

theorem read_label (b : Box d) (i : Fin d) : label b i.val = omission (axis b i) := by
  simp [label,i.isLt]

def Appears (J : List (Fin d)) (v : Window d) (b : Box d) :=
  ∃ x : Row, vol (stamp J v x) b = 1

open scoped Classical

noncomputable def rows (J : List (Fin d)) (v : Window d) :
    List (Box d) → FiberPair.Fam
  | [] => []
  | b::l => if Appears J v b then label b :: rows J v l else rows J v l

private theorem letters (J : List (Fin d)) (x y : Row) :
    FiberPair.hitOn (names J) x y = 1 ↔ ∀ i ∈ J, x i.val ≠ y i.val := by
  induction J with
  | nil => simp [names,FiberPair.hitOn]
  | cons i l ih =>
    change (if x i.val = y i.val then 0 else FiberPair.hitOn (names l) x y) = 1 ↔ _
    by_cases h : x i.val = y i.val <;> simp [h,ih]

private theorem pair_letter (a : Side) (y : Fin 3) (h : isPair a=1) :
    overlap (some y) a = 1 ↔ omission a ≠ y := by
  cases a with
  | one _ => contradiction
  | omitOne z => clear h; revert z y; decide

theorem row_hit (hp : Appears J c b) (hq : ∀ i ∈ J, isPair (axis b i)=1) (x : Row) :
    FiberPair.hitOn (names J) (label b) x = mark b (stamp J c x) := by
  have he : FiberPair.hitOn (names J) (label b) x = 1 ↔ vol (stamp J c x) b = 1 := by
    rw [letters]
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := hp
      apply carry_mark ((stamp_shares J c y).symm.trans (stamp_shares J c x)) hy
      intro i hi
      rw [read_stamp,ite_eq_left hi,pair_letter _ _ (hq i hi),←read_label]
      exact hx i hi
    · intro hx i hi
      have ha := vol_compatible hx i
      rwa [read_stamp,ite_eq_left hi,pair_letter _ _ (hq i hi),←read_label] at ha
  unfold mark
  have := FiberPair.hit_bit (names J) (label b) x
  split <;> omega

def Common (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  ∀ b ∈ L, Appears J v b → ∀ i ∈ J, isPair (axis b i)=1

theorem from_panel (hu : Uniform L I c J) (hj : J ⊆ I) {v : Window d}
    (hv : shares I c v) : Common L J v := by
  rintro b hb ⟨x,hx⟩ i hi
  exact hu _ (hv.trans ((stamp_shares J v x).restrict hj)) _ (recorded hb hx) i hi

theorem frequency (hp : Common L J c) (x : Row) :
    FiberPair.freq (names J) (rows J c L) x = countAt L (stamp J c x) := by
  rw [←count_marks]
  unfold FiberPair.freq
  induction L with
  | nil => simp [rows]
  | cons b l ih =>
    have hl : Common l J c := fun e he => hp e (List.mem_cons_of_mem b he)
    rw [rows,total_cons]
    split
    · next h => rw [total_cons,row_hit h (hp b List.mem_cons_self h),ih hl]
    · next h =>
      have he : vol (stamp J c x) b ≠ 1 := fun r => h ⟨x,r⟩
      simp only [ih hl,mark,ite_eq_right he,Nat.zero_add]

end Ternary.Heron
