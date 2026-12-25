import Ternary.StiltPrice

/-! Symmetric accounting for a fixed pair and all its extensions. -/
namespace Ternary.Stilt
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Sora Myrtle
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {f : Plan d}

def table (L : List (Box d)) (w : Nat → Nat) : Array3 d :=
  fun i j k => w (size3 L i j k)

def blocks (L : List (Box d)) (w : Nat → Nat) := sumT (once (table L w))

theorem flat (L : List (Box d)) (w : Nat → Nat) (w0 : w 0=0) :
    sumT (table L w) = 6*blocks L w := by
  apply sym_counts
  · intro a b c; unfold table; rw [size12 L a b]
  · intro a b c; unfold table; rw [size23 L a b]
  · intro a b c e; have z : size3 L a b c=0 := ite_eq_right e
    exact (congrArg w z).trans w0

theorem single (a : Fin d) (n : Nat) :
    sumI (fun i => if i=a then n else 0) = n := by
  have h : (fun i => if i=a then n else 0) =
      (fun i => n * if i=a then 1 else 0) := by funext i; split <;> simp
  rw [h,sumI_mul,sumI_delta,Nat.mul_one]

theorem six_cells (L : List (Box d)) (w : Nat → Nat) (a b c : Fin d) :
    let v := table L w a b c
    table L w b a c = v ∧ table L w a c b = v ∧
    table L w c a b = v ∧ table L w b c a = v ∧ table L w c b a = v := by
  unfold table
  rw [size12 L b a,size23 L a c,size12 L c a,size23 L a c,size23 L b c,
    size12 L b a,size12 L c b,size23 L b c,size12 L b a]
  simp

theorem pair_mass (L : List (Box d)) (w : Nat → Nat) (w0 : w 0=0) (i j : Fin d) :
    sumI (table L w i j) ≤ blocks L w := by
  let F : Array3 d := fun a b c => if a=i then if b=j then table L w i j c else 0 else 0
  have e : sumT F = sumI (table L w i j) := by
    have z (a b) : sumI (F a b) =
        if a=i then if b=j then sumI (table L w i j) else 0 else 0 := by
      by_cases h : a=i <;> by_cases g : b=j <;> simp [F,h,g,sumI_zero]
    have y (a) : sumI (fun b => sumI (F a b)) =
        if a=i then sumI (table L w i j) else 0 := by
      by_cases h : a=i <;> simp [z,h,single,sumI_zero]
    unfold sumT; simp only [y,single]
  have h (a b c : Fin d) : Six F a b c ≤ table L w a b c := by
    have g := six_cells L w a b c
    have r : ¬Distinct a b c → table L w a b c=0 :=
      fun t => (congrArg w (show size3 L a b c=0 from ite_eq_right t)).trans w0
    unfold Six F
    unfold Distinct at r
    grind
  have t := monoT h
  rw [six_total,e,flat L w w0] at t; omega

end Ternary.Stilt
