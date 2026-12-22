import Ternary.IrisGap
import Ternary.IrisEnergy

/-! A star tail bound for the low bit of any list, also after deleting a coordinate. -/
namespace Ternary.IrisDigits
open Lower Chart SupportCode DawnMix Active IrisGap
set_option maxHeartbeats 2600000
variable {d : Nat}

def pay (L : List (Box d)) := census 1 1 (fun x => err (count L x))
def digit (q : Nat) := q/2%2
def G (d s : Nat) := 4*s-3*d

private theorem flowBit (L : List (Box d)) (W : Nat → Nat) :
    census 1 1 (fun x => stars x*(W (stars x)*(count L x%2))) ≤
    census 1 1 (fun x => (d-stars x)*(W (stars x+1)*(count L x%2))) := by
  let A : List (Box (d+3)) := L.map fun b => (.one 0,.one 0,.one 0,b)
  have t (x : Window d) : bit A [] x = count L x%2 := by
    simp [bit,GaleTie.qty,FlarePick.data,EmberPattern.marked,EmberPattern.tailVol,
      total,A,tail,count]
    erw [List.map_map];rfl
  simpa only [t] using flow A [] W

private theorem square (d s : Nat) (le : s ≤ d) :
    F d s*F d s+(d-s)*F d (s+1) ≤ s*F d s+2*d := by
  have := Nat.mul_le_mul_left (d-s) (show F d (s+1) ≤ F d s+2 by unfold F;omega)
  have := congrArg (fun v => v * F d s) (Nat.sub_add_cancel le)
  by_cases e : d ≤ 2*s
  · have := congrArg (fun t => t*F d s) (show F d s+d=2*s by unfold F;omega)
    grind
  rw [show F d s=0 by unfold F;omega] at *
  grind

def low (L : List (Box d)) := census 1 1 (fun x => count L x%2)

theorem lowCost (L : List (Box d)) : low L ≤ pay L :=
  census_mono 1 1 (fun x => (elementary (count L x)).2.1)

theorem lowSquare (L : List (Box d)) :
    census 1 1 (fun x => (F d (stars x)*F d (stars x))*(count L x%2)) ≤ 2*d*low L := by
  have t (s q : Nat) (l : s≤d) :
      F d s*F d s*(q%2)+(d-s)*(F d (s+1)*(q%2)) ≤ s*(F d s*(q%2))+2*d*(q%2) := by
    simpa only [Nat.add_mul,Nat.mul_assoc] using Nat.mul_le_mul_right (q%2) (square d s l)
  have a := census_mono 1 1 (fun x => t (stars x) (count L x) (stars_le x))
  rw [census_add,census_add,census_mul 1 1 (2*d)] at a
  have := flowBit L (F d)
  unfold low;omega

theorem doubleProd (a b : Nat) : 2*a*b ≤ a*a+b*b := by
  rcases Nat.le_total a b with h|h <;> obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h <;> grind

theorem lowClip (L : List (Box d)) :
    census 1 1 (fun x => G d (stars x+1)*(count L x%2)) ≤ 6*low L := by
  cases d with
  | zero =>
    simp only [low,census,G,stars];omega
  | succ u =>
    let d := u+1
    have k (s q : Nat) : d*(G d (s+1)*(q%2)) ≤
        F d s*F d s*(q%2)+4*d*(q%2) := by
      have a := Nat.mul_le_mul_left d (show G d (s+1) ≤ G d s + 4 by unfold G;omega)
      have b : d*G d s ≤ F d s * F d s := by
        by_cases h : 3*d ≤ 4*s
        · have := congrArg (fun m => d*m) (show G d s + d = 2*F d s by unfold G F;omega)
          have := doubleProd d (F d s)
          grind
        rw [show G d s = 0 by unfold G;omega,Nat.mul_zero];omega
      have := Nat.mul_le_mul_right (q%2) (show d*G d (s+1) ≤ F d s*F d s + 4*d by grind)
      grind
    have a := census_mono 1 1 (fun x => k (stars x) (count L x))
    rw [census_mul,census_add,census_mul 1 1 (4*d)] at a
    apply Nat.le_of_mul_le_mul_left _ (show 0<d from Nat.succ_pos _)
    have t := lowSquare L
    unfold d low at *
    grind

theorem extendStars (i : Fin (d+1)) (x : Window d) (u : Cut) :
    stars (extendAt x i u) = if u=none then stars x+1 else stars x := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change stars (d:=d+1+1) (x.1,extendAt x.2 j u) = _
      change (if x.1=none then stars (extendAt x.2 j u)+1 else stars (extendAt x.2 j u)) =
        if u=none then (if x.1=none then stars x.2+1 else stars x.2)+1
        else (if x.1=none then stars x.2+1 else stars x.2)
      rw [ih]
      split <;> split <;> rfl

theorem extendAxis (i : Fin (d+1)) (x : Window d) (u : Cut) :
    axis (extendAt x i u) i = u := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih j x.2

theorem dropLow (L : List (Box (d+1))) (i : Fin (d+1)) :
    low (Iris.erase L i) ≤ pay L := by
  rw [pay,Iris.lineCensus i]
  apply census_mono
  intro x
  let f := fun u => count L (extendAt x i u)
  have v (q : Nat) (h : err q = 0) : q = 8 := by
    have := (elementary q).2.2
    have := (elementary q).1
    by_cases a : q ≤ 8
    · omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ q by omega)
    simp only [Nat.mul_add,Nat.add_mul] at *
    omega
  have z := (Iris.lineCounts L i x).2
  have t := v (f none);have t0 := v (f (some 0))
  have t1 := v (f (some 1));have t2 := v (f (some 2))
  change count (Iris.erase L i) x%2 ≤ err (f none) +
    (err (f (some 0))+err (f (some 1))+err (f (some 2)))
  change f none + (f (some 0)+f (some 1)+f (some 2)) = 2*count (Iris.erase L i) x at z
  by_cases bad : err (f none) +
    (err (f (some 0))+err (f (some 1))+err (f (some 2))) = 0
  · have := t (by omega);have := t0 (by omega);have := t1 (by omega);have := t2 (by omega);omega
  omega

end Ternary.IrisDigits
