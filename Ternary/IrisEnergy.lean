import Ternary.HaloScale
import Ternary.BeaconPrice
import Ternary.ActiveStrict

/-! Comparing the same second moment at *all* ordered coordinate deletions. -/
namespace Ternary.Iris
open Lower Chart SupportCode DawnMix HaloClip Active
set_option maxHeartbeats 3000000
variable {d : Nat}

def energy (L : List (Box d)) :=
  census 1 1 (fun x => count L x * count L x)

def erase (L : List (Box (d+1))) (i : Fin (d+1)) := L.map (fun b => shrink b i)

def project (L : List (Box (d+3))) (i : Fin (d+3)) (j : Fin (d+2)) (k : Fin (d+1)) :=
  erase (erase (erase L i) j) k

theorem firstThree (A M : List (Box (d+3))) :
    energy (project (A++M) 0 0 0) = overlapMass A M := by
  rw [←doubleCount,energy]
  have z (b : Box (d+3)) :
      shrink (shrink (shrink b 0) 0) 0 = tail b := by
    cases d <;> rfl
  have e (x : Window d) : count (project (A++M) 0 0 0) x = GaleTie.qty A M x := by
    simp [project,erase,count,total,Function.comp_def,z,GaleTie.qty,FlarePick.data,
      EmberPattern.marked,oddHit,EmberPattern.tailVol]
  simp only [e]

private theorem sq (a b : Nat) : 2*a*b ≤ a*a + b*b := by
  rcases Nat.le_total a b with h|h <;> obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h <;> grind

theorem floorEnergy (L : List (Box d)) : L.length^2 ≤ energy L := by
  have t := census_mono 1 1 (fun x => sq (2^d*count L x) L.length)
  have w (n : Nat) : 2*(2^d*n)*L.length = (2*2^d*L.length)*n := by ac_rfl
  have s (n : Nat) : 2^d*n*(2^d*n) = 4^d*(n*n) := by
    rw [show 4^d = 2^d*2^d from Nat.mul_pow 2 2 d];ac_rfl
  simp only [w,s,census_add,census_mul,census_const,census_count,show 1+3*1=4 by rfl] at t
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d |> fun h => Nat.mul_pos h h)
  rw [show 4^d = 2^d*2^d from Nat.mul_pow 2 2 d] at t
  unfold energy;grind

theorem lineCensus (i : Fin (d+1)) (f : Window (d+1) → Nat) :
    census 1 1 f = census 1 1 (fun x : Window d =>
      f (extendAt x i none) + (f (extendAt x i (some 0)) +
      f (extendAt x i (some 1)) + f (extendAt x i (some 2)))) := by
  induction d with
  | zero => rw [show i = 0 by omega];simp [census,extendAt]
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rw [census];simp only [Nat.one_mul];rfl
    | succ j =>
      conv => rhs; rw [census]
      rw [census,ih j]
      apply congrArg (census 1 1)
      funext x
      have ex (u v : Cut) : extendAt (n:=d+1) (v,x) j.succ u = (v,extendAt x j u) := rfl
      simp only [ex,Nat.one_mul]
      omega

private theorem headVol (x : Window d) (b : Box (d+1)) (i : Fin (d+1)) (u : Cut) :
    vol (extendAt x i u) b = overlap u (axis b i) * vol x (shrink b i) := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change overlap x.1 b.1 * vol (extendAt x.2 j u) b.2 =
        overlap u (axis b.2 j) * (overlap x.1 b.1 * vol x.2 (shrink b.2 j))
      rw [ih,Nat.mul_left_comm]

theorem lineCounts (L : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :
    let f := fun u => count L (extendAt x i u)
    let p := count (erase L i) x
    (∀ u, f u ≤ p) ∧ f none + (f (some 0) + f (some 1) + f (some 2)) = 2*p := by
  induction L with
  | nil => simp [count,erase]
  | cons b L ih =>
    have bit (s : Side) (n : Nat) :
        (∀ u, overlap u s*n%2 ≤ n%2) ∧
        overlap none s*n%2 + (overlap (some 0) s*n%2 + overlap (some 1) s*n%2 +
        overlap (some 2) s*n%2) = 2*(n%2) := by
      constructor
      · intro u;rcases overlap_cases u s with h|h|h <;> rw [h] <;> omega
      cases s with
      | one j | omitOne j =>
        rcases (show j=0 ∨ j=1 ∨ j=2 by revert j;decide) with rfl|rfl|rfl <;>
          simp [overlap,Side.hit] <;> omega
    have t := bit (axis b i) (vol x (shrink b i))
    simp only [erase,count,List.map_cons,total_cons,oddHit,headVol] at ih ⊢
    constructor
    · intro u;exact Nat.add_le_add (t.1 u) (ih.1 u)
    omega

private theorem bounds (a b c e p : Nat) (s : a+(b+c+e)=2*p)
    (a0 : a ≤ p) (b0 : b ≤ p) (c0 : c ≤ p) (e0 : e ≤ p) :
    p*p ≤ a*a+(b*b+c*c+e*e) ∧ a*a+(b*b+c*c+e*e) ≤ 2*(p*p) := by
  constructor
  · have ab := sq a b;have ce := sq c e;have big := sq (a+b) (c+e)
    have ww := congrArg (fun v => v*v) s
    grind
  have := Nat.mul_le_mul_left a a0;have := Nat.mul_le_mul_left b b0
  have := Nat.mul_le_mul_left c c0;have := Nat.mul_le_mul_left e e0
  have := congrArg (· * p) s;grind

theorem deleteOne (L : List (Box (d+1))) (i : Fin (d+1)) :
    energy (erase L i) ≤ energy L ∧ energy L ≤ 2*energy (erase L i) := by
  have core (x : Window d) :=
    let t := lineCounts L i x
    bounds _ _ _ _ _ t.2 (t.1 none) (t.1 (some 0)) (t.1 (some 1)) (t.1 (some 2))
  unfold energy
  rw [lineCensus i,←census_mul]
  exact ⟨census_mono 1 1 (fun x => (core x).1),census_mono 1 1 (fun x => (core x).2)⟩

theorem sandwich (L : List (Box (d+3))) (i : Fin (d+3)) (j : Fin (d+2)) (k : Fin (d+1)) :
    energy (project L i j k) ≤ energy L ∧ energy L ≤ 8*energy (project L i j k) := by
  have := deleteOne L i
  have := deleteOne (erase L i) j
  have := deleteOne (erase (erase L i) j) k
  unfold project;omega

theorem comparison (L : List (Box (d+3))) (i a : Fin (d+3)) (j b : Fin (d+2)) (k c : Fin (d+1)) :
    energy (project L i j k) ≤ 8*energy (project L a b c) :=
  Nat.le_trans (sandwich L i j k).1 (sandwich L a b c).2

theorem prefixMass (A M : List (Box (d+3))) :
    overlapMass A M ≤ energy (A++M) ∧ energy (A++M) ≤ 8*overlapMass A M := by
  rw [←firstThree]
  exact sandwich _ _ _ _

end Ternary.Iris
