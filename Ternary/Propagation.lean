import Ternary.Recursion

/-!
# Consequences of a finer four-dimensional inequality
The finite exclusion step is deliberately exposed as a premise.
This file does not introduce an axiom for the classification.
-/
namespace Ternary
open Lower Chart

def price4 (k : Nat) : Nat := [59,52,38,23,0].getD k 0

def FourCut : Prop :=
  ∀ A : List (Box 4), Double A → 606 ≤ total A (fun b => price4 (pairs b))

/-- The only case needing a separate enumeration is the exact optimum
in dimension four. It suffices to know the histogram, not the cover. -/
def OptimalShape : Prop := ∀ A : List (Box 4), Double A → A.length = 21 →
    ∀ g : Nat → Nat, total A (fun b => g (pairs b)) = 9*g 1 + 6*g 3 + 6*g 4

private theorem cost_ge (a b c d e : Nat)
    (size : 22 ≤ a+b+c+d+e)
    (vol : 1*a + 2*b + 4*c + 8*d + 16*e = 162)
    (t₂' : 6480 ≤ 360*a + 480*b + 480*c + 400*d + 0*e)
    (t₃ : 1440 ≤ 240*a + 240*b + 120*c + 0*d + 0*e)
    (t₄ : 60 ≤ 30*a + 20*b + 0*c + 0*d + 0*e) :
    606 ≤ 59*a + 52*b + 38*c + 23*d + 0*e := by
  omega

theorem shape_to_cut (shape : OptimalShape) : FourCut := by
  intro A h
  by_cases e : A.length = 21
  · rw [shape A h e price4]
    decide
  obtain ⟨a,b,c,d,u,hl,hs⟩ := profile_four A
  have hv := volume h
  rw [hs (fun j => 2^j)] at hv
  have test (f m : List Nat) := layer_sum h f m
  simp only [hs (costs 4 0 _ _)] at test
  have := four h
  rw [hs price4]
  exact cost_ge a b c d u (by omega) hv (test [0,0,2] [0,5])
    (test [0,0,0,2] [0,0,5]) (test [0,0,0,0,1] [])

theorem cut_to_five (cut : FourCut) {L : List (Box 5)} (h : Double L) :
    41 ≤ L.length := by
  let f := [0,0,0,0,0,19]
  have hs := lift_cost price4 606 cut L h
  have hcost : ∀ k : Fin 6, costs 5 0 f [] k.val +
      20*((5-k.val)*price4 k.val + 2*k.val*price4 (k.val-1)) + 230*2^k.val ≤ 7360 :=
    by decide +kernel
  have hc := total_le L
    (fun x => costs 5 0 f [] (pairs x) +
      20*((5-pairs x)*price4 (pairs x) + 2*pairs x*price4 (pairs x-1)) + 230*2^pairs x)
    (fun _ => 7360) (fun x _ => hcost ⟨pairs x, Nat.lt_succ_of_le (pairs_le x)⟩)
  rw [total_plus, total_plus, total_scale, total_scale  _ (fun x => 2^pairs x),
    total_const, volume h] at hc
  have hl : 1140 ≤ total L (fun x => costs 5 0 f [] (pairs x)) := layer_sum h f []
  change 9090 ≤ total L (fun x =>
    (5-pairs x)*price4 (pairs x) + 2*pairs x*price4 (pairs x-1)) at hs
  omega

theorem cut_to_six (cut : FourCut) {L : List (Box 6)} (h : Double L) :
    76 ≤ L.length :=
  recursive_bound (b := 41) (fun _ => cut_to_five cut)
    [0,0,0,20,42,128,66] [0,0,25,105,320] 19200 600 192000
    (by decide +kernel) (by decide +kernel) h

theorem cut_to_seven (cut : FourCut) {L : List (Box 7)} (h : Double L) :
    140 ≤ L.length :=
  recursive_bound (b := 76) (fun _ => cut_to_six cut)
    [0,0,0,48,108,216,508,900] [0,0,60,135,540,1270] 115200 1800 1382400
    (by decide +kernel) (by decide +kernel) h

theorem cut_to_eight (cut : FourCut) {L : List (Box 8)} (h : Double L) :
    260 ≤ L.length :=
  recursive_bound (b := 140) (fun _ => cut_to_seven cut)
    [0,0,0,0,48,60,162,254,1276] [0,0,0,60,75,405,635]
    115200 1800 1497600 (by decide +kernel) (by decide +kernel) h

end Ternary
