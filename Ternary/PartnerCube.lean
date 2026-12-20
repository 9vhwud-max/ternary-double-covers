import Ternary.FootPairs
import Ternary.FootApart

/-! Directed cube edges inside a box footprint, and the cost of deleting
one entire class of partners. -/
namespace Ternary.Active.Refine.Foot.Partner
open Lower Chart SupportCode
variable {d : Nat} {B : List (Box 5)} {J : Window 5 → Nat}

abbrev Mask := Window 5 → Nat
abbrev Edge := Fin 5 → Mask

def full (s : Mask) (i : Fin 5) (x : Window 5) :=
  if allAt i s x = 2 then s x else 0

def colour (s : Mask) (c : Box 5) (x : Window 5) := s x * oddHit x c

def delta (b c : Box 5) (i : Fin 5) := if axis b i = axis c i then 0 else 1
def same (b c : Box 5) (i : Fin 5) := if axis b i = axis c i then 1 else 0

def inside (s : Mask) (b c : Box 5) (i : Fin 5) (x : Window 5) :=
  same b c i * full (colour s c) i x

def load (s : Mask) (c : Box 5) := census 1 1 (colour s c)
def debit (s : Mask) (b c : Box 5) := load s c * apart b c
def credit (s : Mask) (b c : Box 5) := ends (inside s b c)

theorem hitbit (b : Box d) (x : Window d) : oddHit x b ≤ 1 := by
  unfold oddHit; omega

theorem col_le (s : Mask) (c : Box 5) (x) : colour s c x ≤ s x := by
  simpa [colour] using Nat.mul_le_mul_left (s x) (hitbit c x)

theorem block_le {s r : Mask} (h : ∀ x, s x ≤ r x) (i : Fin 5) (x) :
    allAt i s x ≤ allAt i r x := by
  simp only [allAt,sum4,sum3]
  exact Nat.add_le_add (h _) (Nat.add_le_add (Nat.add_le_add (h _) (h _)) (h _))

theorem block_odd (b : Box 5) (i : Fin 5) (x) :
    allAt i (fun y => oddHit y b) x ≤ 2 := by
  obtain ⟨n,hn⟩ := factor x b i
  simp only [allAt,sum4,sum3,oddHit,hn]
  cases axis b i with
  | one v | omitOne v =>
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
      simp [overlap,Side.hit] <;> omega

theorem block_full (s : Mask) (i : Fin 5) (x) :
    allAt i (full s i) x = if allAt i s x = 2 then 2 else 0 := by
  have u (v) : allAt i s (put x i v) = allAt i s x := by
    simp only [allAt,sum4,sum3,put_twice]
  by_cases h : allAt i s x = 2
  · rw [ite_eq_left h,← h]
    unfold allAt; simp only [full,u,h,ite_true]
  rw [ite_eq_right h]
  unfold allAt; simp only [full,u,h,ite_false]; rfl

theorem full_le (s : Mask) (i x) : full s i x ≤ s x := by
  unfold full; split <;> omega

theorem bounded (b : Box 5) (s : Mask) (h : ∀ x, s x ≤ oddHit x b)
    (n : census 1 1 s ≤ 32) : ends (full s) ≤ cap (census 1 1 s) := by
  refine edge_bound b s _ h (fun i x => ⟨full_le _ _ _,?_⟩) n
  rw [block_full]; split <;> decide

private theorem sum_same (b c : Box 5) : sumI (same b c) = 5 - apart b c := by
  have e (i) : same b c i + delta b c i = 1 := by unfold same delta; split <;> decide
  have a := congrArg sumI (funext e)
  rw [sumI_add] at a
  change sumI (same b c) + apart b c = 5 at a
  omega

theorem exchange (f : Edge) : ends f = sumI (fun i => census 1 1 (f i)) :=
  census_sumI 1 1 f

private theorem matching {s : Mask} {b c : Box 5} (h : ∀ x, s x ≤ oddHit x b)
    (i : Fin 5) (x) (e : axis b i = axis c i) (a : allAt i (colour s c) x ≠ 0) :
    allAt i (colour s c) x = allAt i s x ∧
    allAt i (fun y => oddHit y b * oddHit y c) x = 2 := by
  obtain ⟨v,m⟩ : ∃ v, colour s c (put x i v) ≠ 0 := by
    apply Classical.byContradiction; intro no
    have z (v) : colour s c (put x i v) = 0 :=
      Classical.byContradiction fun ne => no ⟨v,ne⟩
    simp [allAt,sum4,sum3,z] at a
  have p : oddHit (put x i v) b = 1 := by
    have := h (put x i v)
    have := hitbit b (put x i v)
    have nn : s (put x i v) ≠ 0 := fun k => m (by simp [colour,k])
    omega
  have q : oddHit (put x i v) c = 1 := by
    have := hitbit c (put x i v)
    have nn : oddHit (put x i v) c ≠ 0 := fun k => m (by simp [colour,k])
    omega
  have eq (u) : oddHit (put x i u) b = oddHit (put x i u) c := by
    simpa only [put_twice] using same_side p q e u
  have cs (u) : colour s c (put x i u) = s (put x i u) := by
    have := h (put x i u)
    have := hitbit b (put x i u)
    unfold colour; rw [←eq u]
    rcases (show oddHit (put x i u) b = 0 ∨ oddHit (put x i u) b = 1 by omega) with g|g <;>
      rw [g] <;> simp <;> omega
  have bc (u) : oddHit (put x i u) b * oddHit (put x i u) c = oddHit (put x i u) b := by
    rw [←eq u]
    have := hitbit b (put x i u)
    rcases (show oddHit (put x i u) b = 0 ∨ oddHit (put x i u) b = 1 by omega) with g|g <;>
      rw [g] <;> decide
  have lo : 0 < allAt i (fun y => oddHit y b) x := by
    have := block_le (fun y => Nat.le_trans (col_le s c y) (h y)) i x
    omega
  have hi := block_odd b i x
  have even := Corner.odd_parity x b i
  have two : allAt i (fun y => oddHit y b) x = 2 := by omega
  simp only [allAt,sum4,sum3,cs,bc] at two ⊢
  exact ⟨True.intro,two⟩

theorem overlap_cost {s : Mask} {b : Box 5} (h : ∀ x, s x ≤ oddHit x b) (c : Box 5) :
    (2*load s c)*(5-apart b c) ≤ credit s b c + 2^(5-apart b c)*(5-apart b c) := by
  let z := fun x => oddHit x b * oddHit x c
  have vz : census 1 1 z ≤ 2^(5-apart b c) := by
    simpa [z] using (pair_volume (fun _ => 1) (fun _ => Nat.le_refl _) b c).2
  have step (i) : (2*load s c)*same b c i ≤
      census 1 1 (inside s b c i) + 2^(5-apart b c)*same b c i := by
    by_cases e : axis b i = axis c i
    · have line (x) : 2*allAt i (colour s c) x ≤ allAt i (full (colour s c) i) x + allAt i z x := by
        rw [block_full]
        by_cases a : allAt i (colour s c) x = 0
        · omega
        have p := (matching h (c:=c) i x e a).2
        change allAt i z x = 2 at p
        have := block_le (fun y => Nat.le_trans (col_le s c y) (h y)) i x
        have := block_odd b i x
        split <;> omega
      have q := census_mono 1 1 line
      rw [census_mul,census_add,average,average,average] at q
      unfold inside
      simp only [load,same,e,ite_true,Nat.one_mul,Nat.mul_one]
      change 2*census 1 1 (colour s c) ≤ census 1 1 (full (colour s c) i) + 2^(5-apart b c)
      omega
    simp [same,e]
  have w := sumI_mono step
  rw [sumI_mul,sumI_add,sumI_mul,sum_same] at w
  rw [credit,exchange]
  exact w

def remainder (s : Mask) (c : Box 5) (x : Window 5) := s x - colour s c x

theorem erase_cost {s : Mask} {b : Box 5} (h : ∀ x, s x ≤ oddHit x b)
    (sz : census 1 1 s ≤ 32) (c : Box 5) :
    ends (full s) ≤ cap (census 1 1 s - load s c) + credit s b c + 2*debit s b c := by
  have splitS (x) : s x = remainder s c x + colour s c x :=
    (Nat.sub_add_cancel (col_le s c x)).symm
  have sz' : census 1 1 (remainder s c) + load s c = census 1 1 s := by
    rw [load,←census_add,←funext splitS]
  have base := bounded b (remainder s c) (fun x => Nat.le_trans (Nat.sub_le _ _) (h x)) (by omega)
  rw [show census 1 1 (remainder s c) = census 1 1 s - load s c by omega] at base
  have step (i) : census 1 1 (full s i) ≤
      census 1 1 (full (remainder s c) i) + census 1 1 (inside s b c i) + (2*load s c)*delta b c i := by
    have line (x) : allAt i (full s i) x ≤
        allAt i (full (remainder s c) i) x + allAt i (inside s b c i) x +
        (2*delta b c i)*allAt i (colour s c) x := by
      have sp : allAt i s x = allAt i (remainder s c) x + allAt i (colour s c) x := by
        simp only [allAt,sum4,sum3]; conv => lhs; simp only [splitS]
        omega
      rw [block_full,block_full]
      by_cases e : axis b i = axis c i
      · unfold inside
        simp only [same,delta,e,ite_true,Nat.one_mul,block_full]
        by_cases a : allAt i (colour s c) x = 0
        · rw [a,Nat.add_zero] at sp; rw [sp]; omega
        rw [(matching h i x e a).1]
        omega
      simp only [delta,e,ite_false,Nat.mul_one]
      by_cases a : allAt i (colour s c) x = 0
      · rw [a,Nat.add_zero] at sp; rw [sp]; omega
      split <;> omega
    have q := census_mono 1 1 line
    rw [census_add,census_add,census_mul,average,average,average,average,
      Nat.mul_left_comm (2*delta b c i) 4,Nat.mul_right_comm 2] at q
    unfold load
    omega
  have q := sumI_mono step
  rw [sumI_add,sumI_add,sumI_mul,Nat.mul_assoc] at q
  rw [exchange] at base
  rw [exchange,credit,exchange,debit,apart]
  unfold delta at q
  omega

end Ternary.Active.Refine.Foot.Partner
