import Ternary.FlarePickPrice

/-! Joint descent to all three children of a single free tail coordinate. -/
namespace Ternary.GaleSib
open Lower Chart DawnMix EmberPattern FlarePick
set_option maxHeartbeats 2000000

variable {d : Nat} {x : Window d} {r : Fin d}

/-- The underlying intersections, before taking residues, split exactly. -/
private theorem partition (b : Box d) (hr : axis x r = none) :
    vol x b = tri (fun v => vol (child x r v) b) := by
  induction d with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    cases r using Fin.cases with
    | zero =>
      change x.1 = none at hr
      change overlap x.1 b.1 * vol x.2 b.2 =
        tri (fun v => overlap (some v) b.1 * vol x.2 b.2)
      rw [hr];simp only [tri,overlap,Nat.add_mul]
    | succ i =>
      change overlap x.1 b.1 * vol x.2 b.2 =
        tri (fun v => overlap x.1 b.1 * vol (child x.2 i v) b.2)
      rw [ih (x := x.2) (r := i) b.2 hr]
      simp only [tri,Nat.mul_add]

/-- No nonnegative pricing of the original occurrences loses marks
when the star is replaced by the three letters and the prices are added. -/
theorem transfer (M : List (Box (d+3))) (P : Box (d+3) → Nat)
    {x : Window d} {r : Fin d} (hr : axis x r = none) :
    total M (fun b => P b * (tailVol x b % 2)) ≤
      tri (fun v => total M (fun b => P b * (tailVol (child x r v) b % 2))) := by
  rw [tri,←total_plus,←total_plus]
  apply total_le;intro b _
  rw [←Nat.mul_add,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  have t := partition (tail b) hr
  simp only [tri] at t;unfold tailVol;omega

private def stars (x : Window d) (b : Box d) (r : Fin d) :=
  if axis x r = none then tri (fun v => vol (child x r v) b % 2) else 0

private theorem binary (s : Side) (v : I) : s.hit v = 0 ∨ s.hit v = 1 := by
  cases s with
  | one i | omitOne i => revert i v;decide

private theorem root (x : Window (d+1)) (b : Box (d+1)) :
    stars x b 0 = if x.1 = none then overlap x.1 b.1 * (vol x.2 b.2 % 2) else 0 := by
  change (if x.1 = none then tri (fun v => (b.1.hit v * vol x.2 b.2) % 2) else 0) = _
  split
  · next h =>
    rw [h,overlap,tri,Nat.add_mul,Nat.add_mul]
    rcases binary b.1 0 with e|e <;> rcases binary b.1 1 with f|f <;>
      rcases binary b.1 2 with g|g <;> simp [e,f,g]
  · rfl

private theorem branch (x : Window (d+1)) (b : Box (d+1)) (i : Fin d) :
    stars x b i.succ = overlap x.1 b.1 % 2 * stars x.2 b.2 i := by
  change (if axis x.2 i = none then
        tri (fun v => (overlap x.1 b.1 * vol (child x.2 i v) b.2) % 2) else 0) = _
  unfold stars
  split
  · rcases overlap_cases x.1 b.1 with e|e|e <;> simp [e,tri] <;> omega
  · simp

/-- For an even intersection all odd children together recover its
size modulo four. This is an identity for one occurrence. -/
private theorem residue (x : Window d) (b : Box d) (h : vol x b % 2 = 0) :
    sumI (stars x b) % 4 = vol x b % 4 := by
  induction d with
  | zero => simp [vol] at h
  | succ n ih =>
    rw [sumI,root]
    simp only [branch,sumI_mul]
    rw [vol] at h ⊢
    rcases overlap_cases x.1 b.1 with e|e|e
    · simp [e]
    · rw [e,Nat.one_mul] at h
      have := ih x.2 b.2 h
      simp [e,h,this]
    · have h0 : x.1 = none := by
        cases c : x.1 with
        | none => rfl
        | some v =>
          rw [c,overlap] at e
          have := binary b.1 v;omega
      rw [ite_eq_left h0,e];simp;omega

private def deg (A : List (Box (d+3))) (P : Box (d+3) → Nat) (x : Window d) :=
  total A (fun b => P b * (tailVol x b % 2))

private def flux (A : List (Box (d+3))) (P : Box (d+3) → Nat) (x : Window d) (r : Fin d) :=
  if axis x r = none then tri (fun v => deg A P (child x r v)) else 0

variable {P : Box (d+3) → Nat}

private theorem census (A : List (Box (d+3))) (hp : ∀ b, P b = 0 ∨ P b = 1)
    (z : data x A = 0) :
    sumI (flux A P x) % 4 = total A (fun b => P b * tailVol x b) % 4 := by
  induction A with
  | nil =>
    have zero : flux [] P x = fun _ => 0 := by
      funext i;simp [flux,deg,tri]
    rw [zero,sumI_zero];rfl
  | cons b A ih =>
    have add : flux (b :: A) P x = fun i => P b * stars x (tail b) i + flux A P x i := by
      funext i;unfold flux stars
      split
      · simp only [deg,total_cons,tailVol,tri,Nat.mul_add];omega
      · simp
    have e : data (d := d) x (b :: A) = tailVol x b % 2 + data x A :=
      total_cons b A (fun c => tailVol x c % 2)
    have q := ih (by omega)
    have t := residue x (tail b) (show tailVol x b % 2 = 0 by omega)
    change sumI (stars x (tail b)) % 4 = tailVol x b % 4 at t
    rw [add,sumI_add,sumI_mul,total_cons]
    rcases hp b with h|h <;> rw [h] <;> omega

private theorem bound (A : List (Box (d+3))) (hp : ∀ b, P b = 0 ∨ P b = 1) :
    deg A P x ≤ data x A ∧ deg A P x % 2 = total A (fun b => P b * tailVol x b) % 2 := by
  unfold deg data marked
  induction A with
  | nil => exact ⟨Nat.zero_le _,rfl⟩
  | cons b A ih =>
    simp only [total_cons]
    rcases hp b with h|h <;> rw [h] <;> omega

private theorem triangle (A : List (Box (d+3))) (P : Box (d+3) → Nat)
    (hr : axis x r = none) (v : I) :
    2 * deg A P (child x r v) ≤ deg A P x + tri (fun w => deg A P (child x r w)) := by
  simp only [deg,tri,←total_scale,←total_plus]
  apply total_le;intro b _
  rw [Nat.mul_left_comm,←Nat.mul_add,←Nat.mul_add,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  have t := partition (tail b) hr
  simp only [tri] at t;unfold tailVol
  have e : v = 0 ∨ v = 1 ∨ v = 2 := by revert v;decide
  rcases e with e|e|e <;> subst v <;> omega

private theorem zero (f : Fin d → Nat) (hf : ∀ i, f i % 4 = 0) :
    sumI f % 4 = 0 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have := hf 0
    have := ih (fun i => f i.succ) (fun i => hf i.succ)
    rw [sumI];omega

/-- A residue-two point forces three simultaneous positive child degrees
at this same point, not just positive unconditioned window totals. -/
theorem siblingDegrees {A : List (Box (d+3))} (hp : ∀ b, P b = 0 ∨ P b = 1)
    (z : data x A = 0) (q : total A (fun b => P b * tailVol x b) % 4 = 2)
    (ev : ∀ y : Window d, total A (fun b => P b * tailVol y b) % 2 = 0) :
    ∃ r : Fin d, axis x r = none ∧ ∀ v : I,
      2 ≤ total A (fun b => P b * (tailVol (child x r v) b % 2)) := by
  have nz : ∃ r, flux A P x r % 4 ≠ 0 := by
    apply Classical.byContradiction;intro h
    have e := zero (flux A P x) (fun i => Classical.byContradiction fun n => h ⟨i,n⟩)
    rw [census A hp z,q] at e;contradiction
  obtain ⟨r,t⟩ := nz
  have hr : axis x r = none := by
    apply Classical.byContradiction;intro h
    simp [flux,h] at t
  have e (v : I) : deg A P (child x r v) % 2 = 0 :=
    (bound A hp).2.trans (ev _)
  refine ⟨r,hr,?_⟩
  intro v
  change 2 ≤ deg A P (child x r v)
  have a := (bound (x:=x) A hp).1
  have := e 0;have := e 1;have := e 2
  have := triangle A P hr 0;have := triangle A P hr 1;have := triangle A P hr 2
  simp only [flux,hr,ite_true,tri] at *
  have e' : v = 0 ∨ v = 1 ∨ v = 2 := by revert v;decide
  rcases e' with h|h|h <;> subst v <;> omega

theorem siblings {A M : List (Box (d+3))} (h : Mixed A M) (z : data x A = 0)
    (q : ∃ i j k, tr A x i j k % 4 = 2) :
    ∃ r : Fin d, axis x r = none ∧ ∀ v : I, 2 ≤ data (child x r v) A := by
  obtain ⟨i,j,k,q⟩ := q
  let P (b : Box (d+3)) := (first b).hit i * (second b).hit j * (third b).hit k
  have hp (b) : P b = 0 ∨ P b = 1 := by
    rcases binary (first b) i with a|a <;> rcases binary (second b) j with u|u <;>
      rcases binary (third b) k with w|w <;> simp [P,a,u,w]
  have ev (y : Window d) : tr A y i j k % 2 = 0 := by
    have e : (tr A y i j k + 2 * tr M y i j k) % 4 = 2 := rows h y i j k
    omega
  obtain ⟨r,hr,w⟩ := siblingDegrees hp z q ev
  exact ⟨r,hr,fun v => Nat.le_trans (w v) (bound A hp).1⟩

end Ternary.GaleSib
