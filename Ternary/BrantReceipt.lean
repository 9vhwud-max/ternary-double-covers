import Ternary.AukQuartet

namespace Ternary.Brant
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover
open Heron Pine
open Auk

/-! Uniform counts, axis exchanges and the heavy window budget. -/

section
/-- Uniform window census. -/
abbrev tally (f : Weight d) := census 1 1 f

/-- The two elementary costs of the cover. -/
abbrev mass (L : List (Box d)) := tally (countAt L)
abbrev haze (L : List (Box d)) := tally (storm L)

theorem axis_eq {f g : Fin d → Nat} (h : ∀ i, f i=g i) : sumI f=sumI g :=
  congrArg sumI (funext h)

theorem axes_const (n a : Nat) : sumI (fun _ : Fin n => a)=n*a := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => rw [sumI,ih,Nat.succ_mul,Nat.add_comm]

theorem axis_mul (f : Fin d → Nat) (a : Nat) :
    sumI (fun i => f i * a)=sumI f * a := by
  simp only [Nat.mul_comm _ a,sumI_mul]

theorem across {n : Nat} (f : Fin n → Fin d → Nat) :
    sumI (fun i => sumI (fun j => f i j))=sumI (fun j => sumI (fun i => f i j)) := by
  induction n with
  | zero =>
    change 0=sumI (fun _ : Fin d => 0)
    rw [sumI_zero]
  | succ n ih =>
    change sumI (fun j => f 0 j) + sumI (fun i : Fin n => sumI (fun j => f i.succ j)) =
      sumI (fun j => f 0 j + sumI (fun i : Fin n => f i.succ j))
    rw [sumI_add,ih (fun i j => f i.succ j)]

theorem tally_axes {n : Nat} (f : Window d → Fin n → Nat) :
    tally (fun v => sumI (fun i => f v i)) = sumI (fun i => tally (fun v => f v i)) := by
  unfold tally
  induction n with
  | zero =>
    change census 1 1 (fun _ : Window d => 0)=0
    simp [census_const]
  | succ n ih =>
    change census 1 1 (fun v => f v 0 + sumI (fun i : Fin n => f v i.succ)) =
      census 1 1 (fun v => f v 0) + sumI (fun i : Fin n => census 1 1 (fun v => f v i.succ))
    rw [census_add,ih (fun v i => f v i.succ)]

theorem tally_right (f : Weight d) (a : Nat) :
    tally (fun v => f v*a)=tally f*a := by
  simp only [tally,Nat.mul_comm _ a,census_mul]

theorem four_haze (L : List (Box d)) : 4*haze L ≤ mass L := by
  unfold haze mass tally
  rw [←census_mul]
  apply census_mono
  intro v
  unfold storm; split <;> omega
end

/-! Transport each single request to its three children. -/

section
/-- At a child, record whether the parent's unique request is on this axis. -/
noncomputable def tick (L : List (Box d)) (v : Window d) (i : Fin d) :=
  if axis v i=none then 0 else ask L (put v i none) i

noncomputable def degree (L : List (Box d)) (v : Window d) := sumI (tick L v)

theorem tick_le (L : List (Box d)) (v : Window d) (i : Fin d) : tick L v i≤1 := by
  unfold tick; split
  · decide
  exact Nat.le_trans (sumI_ge _ _) (capacity L _)

theorem tick_live {i : Fin d} (h : tick L c i = 1) : live L c i=1 := by
  have hi : axis c i≠none := by intro e; simp [tick,e] at h
  have ha : ask L (put c i none) i=1 := by simpa [tick,hi] using h
  unfold ask at ha
  split at ha
  · next ht => simp [live,hi,ht.1,ht.2.2]
  contradiction

theorem degree_cap (L : List (Box d)) (v : Window d) : degree L v ≤ d := by
  have h := sumI_mono (tick_le L v)
  rw [axes_const,Nat.mul_one] at h
  exact h

theorem nonempty (h : Double L) {i : Fin d} (e : tick L c i=1) :
    2 ≤ countAt L c := endpoint_nonzero h (tick_live e)

theorem supported (h : Double L) (v : Window d) (hn : 0 < degree L v) :
    2 ≤ countAt L v := by
  apply Classical.byContradiction
  intro t
  have hz (i : Fin d) : tick L v i=0 := by
    have := tick_le L v i
    by_cases e : tick L v i=1
    · exact False.elim (t (nonempty h e))
    omega
  simp [degree,funext hz,sumI_zero] at hn

theorem requests (L : List (Box d)) (p : Window d) {i : Fin d} (he : axis p i≠none) :
    ask L p i=0 := by
  unfold ask; split
  · next t => exact False.elim (he t.2.1)
  rfl

theorem given (L : List (Box d)) (i : Fin d) (p : Window d) (ha : axis p i=none)
    (x : Ink) : tick L (child p i x) i=ask L p i := by
  simp [tick,child_axis,undo_child p i x ha]
end

/-! Shared receipts for arbitrary sets of nearby exceptional windows. -/

section
/-- A marked parent and all three letter children are counted with equal weight. -/
theorem transfer (L : List (Box d)) (i : Fin d) (f : Weight d) :
    tally (fun v => tick L v i * f (put v i none)) =
      3*tally (fun p => ask L p i * f p) := by
  let g := fun v => tick L v i * f (put v i none)
  have he (p : Window d) :
      (if axis p i=none then sum3 (fun x => g (child p i x)) else 0)=
        3*(ask L p i*f p) := by
    by_cases hp : axis p i=none
    · simp only [hp,ite_true,sum3,g,given L i p hp,undo_child p i _ hp]
      omega
    simp [hp,requests L p hp]
  have hu (p : Window d) : (if axis p i=none then 0 else g p)=g p := by
    by_cases hp : axis p i=none <;> simp [g,tick,hp]
  have a := transport 1 1 i g
  rw [funext he,funext hu,census_mul,Nat.one_mul,Nat.one_mul] at a
  exact a.symm

theorem transferred (L : List (Box d)) : tally (degree L) =
    3*tally (fun v => sumI (ask L v)) := by
  have he (i : Fin d) : tally (fun v => tick L v i)=3*tally (fun v => ask L v i) := by
    simpa using transfer L i (fun _ => 1)
  unfold degree
  rw [tally_axes (fun v i => tick L v i),tally_axes (fun v i => ask L v i)]
  simp only [he,sumI_mul]

theorem requests_total (h : Double L) :
    6*4^d ≤ 3*mass L + 2*tally (degree L) := by
  rw [transferred]
  have ht := base_price h 1 1
  change 2*4^d ≤ mass L + 2*tally (fun v => sumI (ask L v)) at ht
  omega

noncomputable def bill (L : List (Box d)) (I : List (Fin d)) (i : Fin d) (v : Window d) :=
  tick L v i * busy L I (put v i none)

theorem bill_bound (h : Double L) (I : List (Fin d)) :
    2*sumI (fun i => tally (bill L I i)) ≤ 3*2^I.length*mass L := by
  have he (i : Fin d) : tally (bill L I i)=3*tally (fun v => ask L v i * busy L I v) :=
    transfer L i _
  have hp (v : Window d) : sumI (fun i => ask L v i * busy L I v) ≤ busy L I v := by
    rw [axis_mul]
    simpa using Nat.mul_le_mul_right (busy L I v) (capacity L v)
  have ht := census_mono 1 1 hp
  have hu := busy_mass h I
  have hf := tally_axes (fun v i => ask L v i * busy L I v)
  change tally _ ≤ tally (busy L I) at ht
  rw [hf] at ht
  simp only [he,sumI_mul]
  change 2*tally (busy L I) ≤ 2^I.length*mass L at hu
  rw [Nat.mul_assoc 3 (2^I.length)]
  omega
end

end Ternary.Brant
