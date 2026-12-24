import Ternary.VioletOrder

/-! Labelled four-dimensional intersections read in either order. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

abbrev Probe := Box 6 → Nat → Nat

def wt0 : Probe := fun _ k => if k=0 then 1 else 0
def wt1 : Probe := fun _ k => if k=1 then 1 else 0
def wtSize : Probe := fun _ _ => 1
def col (r : I) : Probe := fun x k => if k=1 then bit x r else 0

def inspect (L : List (Box 6)) (s : I) (u : Letter) (t : I) (v : Letter) (f : Probe) :=
  total L (fun x => (axis x s).hit u * ((axis x t).hit v *
    f x (pairs x - (bit x s + bit x t))))

variable {L : List (Box 6)} {s t r : I} {u v : Letter}

theorem exchange (L : List (Box 6)) (s : I) (u : Letter) (t : I) (v : Letter) (f : Probe) :
    inspect L s u t v f = inspect L t v s u f := by
  unfold inspect
  apply congrArg (total L); funext x
  rw [Nat.add_comm (bit x s),Nat.mul_left_comm]

theorem view_at (L : List (Box 6)) (s : I) (u : Letter) (t : I) (v : Letter)
    (g : Fin 5) (e : ∀ x : Box 6, axis (shrink x s) g = axis x t)
    (f : Probe) (w : Box 4 → Nat)
    (vw : ∀ x, f x (pairs x - (bit x s + bit x t)) = w (shrink (shrink x s) g)) :
    inspect L s u t v f = total (restrictList (restrictList L s u) g v) w := by
  rw [restrict_total,restrict_total]
  simp only [inspect,vw,e]

theorem rest (x : Box 6) (s t : I) (g : Fin 5)
    (e : ∀ x : Box 6, axis (shrink x s) g = axis x t) :
    pairs x - (bit x s + bit x t) = pairs (shrink (shrink x s) g) := by
  have p := pairs_shrink x s
  have q := pairs_shrink (shrink x s) g
  rw [e] at q
  unfold bit
  omega

theorem cheap_nine {A : List (Box 4)} (h : Double A) :
    (A.length ≤ 22 → C A 1 ≤ 9) ∧ (A.length = 21 → C A 1 = 9) := by
  have a : C A 1 = (band (table A)).grade.b := by
    unfold C
    rw [rank_table A (fun k => if k=1 then 1 else 0),band_ranks]
    simp
  rw [a]
  have e := (grade_tot (band (table A))).trans (band_size A)
  rw [← e]
  have w : cheap.all (fun g => decide (g.b ≤ 9)) = true := by decide +kernel
  constructor
  · intro hm
    exact of_decide_eq_true (List.all_eq_true.mp w _ ((fair_case h).small hm))
  · intro hm
    rw [(fair_case h).min hm]; rfl

structure Law (m a b : Nat) : Prop where
  floor : 21 ≤ m
  even : a % 2 = 0
  odd : a = 0 → b % 2 = 1
  small : m ≤ 22 → b ≤ 9
  min : m = 21 → b = 9

theorem law4 {A : List (Box 4)} (h : Double A) : Law A.length (C A 0) (C A 1) := by
  have r := volume h
  rw [Yarrow.sum4 A (fun k => 2^k)] at r
  change 1*C A 0 + 2*C A 1 + 4*C A 2 + 8*C A 3 + 16*C A 4 = 162 at r
  exact ⟨four_exact.2 _ h,by omega,by omega,(cheap_nine h).1,(cheap_nine h).2⟩

theorem law (h : Double L) (hn : s ≠ t) (u v : Letter) :
    Law (inspect L s u t v wtSize) (inspect L s u t v wt0) (inspect L s u t v wt1) := by
  obtain ⟨g,e⟩ := keep s t hn
  have a := law4 (restrict_double (restrict_double h s u) g v)
  rw [view_at L s u t v g e wtSize (fun _ => 1) (fun _ => rfl),total_const,Nat.one_mul,
      view_at L s u t v g e wt0 (fun x => if pairs x=0 then 1 else 0)
        (fun x => by unfold wt0; rw [rest x s t g e]),
      view_at L s u t v g e wt1 (fun x => if pairs x=1 then 1 else 0)
        (fun x => by unfold wt1; rw [rest x s t g e])]
  exact a

theorem retained (_hn : s ≠ t) (hs : s ≠ r) (ht : t ≠ r)
    (g : Fin 5) (e : ∀ x : Box 6, axis (shrink x s) g = axis x t) :
    ∃ k : Fin 4, ∀ x : Box 6, axis (shrink (shrink x s) g) k = axis x r := by
  obtain ⟨j,hj⟩ := keep s r hs
  have ne : g ≠ j := by
    intro w
    subst j
    let f (i : I) : Side := if i=t then .one 0 else .one 1
    have a := (e (word f)).symm.trans (hj (word f))
    simp [Cedar.get,f,Ne.symm ht] at a
  obtain ⟨k,hk⟩ := keep g j ne
  exact ⟨k,fun x => (hk _).trans (hj x)⟩

theorem column (h : Double L) (hn : s ≠ t) (hs : s ≠ r) (ht : t ≠ r)
    (a : inspect L s u t v wt0 = 0) : inspect L s u t v (col r) ≠ 1 := by
  obtain ⟨g,e⟩ := keep s t hn
  obtain ⟨k,hk⟩ := retained hn hs ht g e
  rw [view_at L s u t v g e wt0 (fun x => if pairs x=0 then 1 else 0)
        (fun x => by unfold wt0; rw [rest x s t g e])] at a
  rw [view_at L s u t v g e (col r) (fun x => if pairs x=1 then isPair (axis x k) else 0)
        (fun x => by unfold col; rw [hk,rest x s t g e]; rfl)]
  exact Xi_no_one (restrict_double (restrict_double h s u) g v) a k

end Ternary.Violet
