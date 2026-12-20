import Ternary.MixedFiber
import Ternary.Wheel
import Ternary.RealMixedRank

/-! Completing a binary multiplicity pattern to a genuine exact double
cover in one more coordinate. The extra coordinate is placed first. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Lower Chart SupportCode
variable {d : Nat}

def pointWindow : {n : Nat} → Point n → Window n
  | 0, _ => ()
  | _+1, p => (some p.1,pointWindow p.2)

private theorem point_hit (p : Point d) (b : Box d) :
    vol (pointWindow p) b = hit b p ∧ hit b p ≤ 1 := by
  induction d with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨a,w⟩ := ih p.2 b.2
    have bit (s : Side) (x : Fin 3) : s.hit x ≤ 1 := by
      cases s with
      | one v | omitOne v => revert v x; decide
    have h := bit b.1 p.1
    change b.1.hit p.1 * vol (pointWindow p.2) b.2 = b.1.hit p.1 * hit b.2 p.2 ∧
      b.1.hit p.1 * hit b.2 p.2 ≤ 1
    rw [a]
    exact ⟨rfl,Nat.le_trans (Nat.mul_le_mul h w) (by decide)⟩

theorem point_count (L : List (Box d)) (p : Point d) : count L (pointWindow p) = tally L p := by
  apply congrArg (total L)
  funext b
  rw [oddHit,(point_hit p b).1]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (point_hit p b).2)

/-- Add a side in the first (new) coordinate. -/
def slab (s : Side) (L : List (Box d)) : List (Box (d+1)) := L.map (fun b => (s,b))

def blank (L : List (Box d)) (p : Point d) := if tally L p = 0 then 1 else 0

def completion (L : List (Box d)) : List (Box (d+1)) :=
  let H := Wheel.fill (blank L)
  slab (.one 0) L ++ slab (.omitOne 0) L ++
    slab (.omitOne 0) H ++ slab (.omitOne 1) H ++ slab (.omitOne 2) H

private theorem tally_slab (s : Side) (L : List (Box d)) (v : Fin 3) (p : Point d) :
    tally (slab s L) (v,p) = s.hit v * tally L p := by
  induction L with
  | nil => exact (Nat.mul_zero _).symm
  | cons b l ih =>
    change s.hit v * hit b p + tally (slab s l) (v,p) = s.hit v * (hit b p + tally l p)
    rw [ih,Nat.mul_add]

private theorem tally_split (A B : List (Box d)) (p : Point d) :
    tally (A++B) p = tally A p + tally B p := by simp [tally]

theorem completion_double (L : List (Box d)) (valid : ∀ p, tally L p = 0 ∨ tally L p = 2) :
    Double (completion L) := by
  rintro ⟨v,p⟩
  have H : tally (Wheel.fill (blank L)) p = if tally L p = 0 then 1 else 0 :=
    Wheel.tally_fill _ _
  unfold completion
  erw [tally_split,tally_split,tally_split,tally_split,tally_slab,tally_slab,
    tally_slab,tally_slab,tally_slab,H]
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
    rcases valid p with a|a <;> rw [a] <;> decide

private theorem count_split (A B : List (Box d)) (x : Window d) :
    count (A++B) x = count A x + count B x := by simp [count,total]

private theorem count_single (L : List (Box d)) (x : Window d) :
    count (slab (.one 0) L) (none,x) = count L x := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    change (1 * vol x b) % 2 + count (slab (.one 0) l) (none,x) = oddHit x b + count l x
    rw [Nat.one_mul,ih]
    rfl

private theorem count_pair (L : List (Box d)) (x : Window d) (v : Fin 3) :
    count (slab (.omitOne v) L) (none,x) = 0 := by
  have size : overlap none (.omitOne v) = 2 := by revert v; decide
  induction L with
  | nil => rfl
  | cons b l ih =>
    change (overlap none (.omitOne v) * vol x b) % 2 + count (slab (.omitOne v) l) (none,x) = 0
    rw [size,ih]; omega

theorem completion_star (L : List (Box d)) (x : Window d) :
    count (completion L) (none,x) = count L x := by
  unfold completion
  erw [count_split,count_split,count_split,count_split,count_single,count_pair,count_pair,
    count_pair,count_pair]
  omega

private theorem field_split (A B : List (Box d)) (x : Window d) (j : Fin d) :
    field (A++B) j x = field A j x + field B j x := by simp [field,total]

private theorem field_slab (s : Side) (L : List (Box d)) (j : Fin d) (x : Window d) (u : Cut) :
    field (slab s L) j.succ (u,x) = overlap u s * field L j x := by
  induction L with
  | nil => exact (Nat.mul_zero _).symm
  | cons b l ih =>
    change overlap u s * markAt x b j + field (slab s l) j.succ (u,x) =
      overlap u s * (markAt x b j + field l j x)
    rw [ih,Nat.mul_add]

private theorem field_blank (L : List (Box d)) (j : Fin d) (x : Window d) :
    field (Wheel.fill (blank L)) j x = 0 := by
  have eq : (Wheel.fill (blank L)).map (fun b => markAt x b j) =
      (Wheel.fill (blank L)).map (fun _ => 0) :=
    List.map_congr_left fun b m => (Wheel.atom _ _ _ m).2 j
  unfold field total
  rw [eq]
  exact (total_const _ 0).trans (Nat.zero_mul _)

theorem completion_field (L : List (Box d)) (j : Fin d) (x : Window d) (u : Cut) :
    field (completion L) j.succ (u,x) % 2 = field L j x % 2 := by
  unfold completion
  erw [field_split,field_split,field_split,field_split,field_slab,field_slab,field_slab,
    field_slab,field_slab,field_blank]
  simp only [Nat.mul_zero,Nat.add_zero]
  rw [←Nat.add_mul]
  have coeff : (overlap u (.one 0) + overlap u (.omitOne 0)) % 2 = 1 := by
    cases u with
    | none => decide
    | some v => revert v; decide
  rw [Nat.mul_mod,coeff,Nat.one_mul,Nat.mod_mod]

def realCover : List (Box 6) := completion B

theorem realDouble : Double realCover := by
  apply completion_double
  intro p
  rw [←point_count]
  exact zero_or_two _

theorem realStar (x : Window 5) : count realCover (none,x) = count B x :=
  completion_star B x

theorem realField (j : Fin 5) (x : Window 5) (u v : Cut) :
    field realCover j.succ (u,x) % 2 = field realCover j.succ (v,x) % 2 :=
  (completion_field B j x u).trans (completion_field B j x v).symm

theorem realFive : Five realCover := rankFive realField

theorem realSize : realCover.length = 183 := by
  have e : blank B = fun p => if fast (pointWindow p) = 0 then 1 else 0 := by
    funext p
    rw [blank,←point_count,count_eq]
  have w : (Wheel.fill (blank B)).length = 51 := by
    rw [e]
    decide +kernel
  have len (s : Side) (L : List (Box 5)) : (slab s L).length = L.length :=
    List.length_map (fun b => (s,b))
  simp only [realCover,completion,List.length_append,len,w,length]

end Ternary.Active.Refine.Foot.Mixed
