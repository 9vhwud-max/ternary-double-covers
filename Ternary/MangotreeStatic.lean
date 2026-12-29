import Ternary.MangotreeTable

/-! On each physical edge evaluate the two quotes and their common rebate. -/
namespace Ternary.Mangotree
open Lower Chart
set_option maxHeartbeats 4180000
set_option maxRecDepth 4186

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}

abbrev Layout (d : Nat) := Fin d → Box d → Bool

def fixed (r : Layout d) : Switch d := fun i _ b => r i b=true

theorem static_gate (r : Layout d) (i : Fin d) (x : Window d) (b : Box d) :
    gate (fixed r) i x b=if r i b then 1 else oddHit x b := by
  have u : oddHit x b=0 ∨ oddHit x b=1 := by unfold oddHit;omega
  rcases u with u|u <;> cases e : r i b <;> simp [gate,fixed,e,u]

theorem quoted (r : Layout d) (h : isPair (axis b i)=1) (c : Box d) :
    2*endFee (fixed r) i b c =
      if r i b then (1+samePair (axis b i) (axis c i))*capacity b c
      else 2*headcount b c := by
  cases e : r i b
  · simp only [endFee,static_gate,e,Bool.false_eq_true,ite_false,keep_end h,headcount]
  simp only [endFee,static_gate,e,ite_true,Nat.one_mul,letter_hits]

theorem common_only (m : samePair s t=1) : s=t ∧ isPair s=1 ∧ isPair t=1 := by
  unfold samePair at m
  split at m
  · rename_i q;exact ⟨q,m,q ▸ m⟩
  contradiction

noncomputable def together (b c : Box d) (p q : Bool) :=
  if p then (if q then capacity b c else headcount c b)
  else if q then headcount b c else joined b c

theorem rebate (r : Layout d) (m : samePair (axis b i) (axis c i)=1) :
    bothFee (fixed r) i b c=together b c (r i b) (r i c) := by
  obtain ⟨_,a,z⟩ := common_only m
  have w (x : Window d) : oddHit x c*visibly i b c x=endMark x c b := by
    rw [←keep_end z,visibly,visibly,litSwap]
  have v := letter_hits i b c
  rw [m] at v
  have g : census 1 1 (visibly i b c)=capacity b c := by omega
  cases p : r i b <;> cases q : r i c <;>
    simp only [bothFee,static_gate,p,q,together,Bool.false_eq_true,ite_false,ite_true,
      Nat.mul_one,Nat.one_mul,keep_both a,keep_end a,w,joined,headcount,g]

end Ternary.Mangotree
