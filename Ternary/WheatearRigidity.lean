import Ternary.WheatearCut

/-! The parity budget is exceeded only by panels at thirteen. -/
namespace Ternary.Wheatear
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Woodcock

theorem pure_singles (p : Twice L) (s : L.length=13)
    (i : Fin (d+1)) (f : total L (HaloAxis.flag i)=L.length)
    (w : ¬∃ v, ∀ b∈L, axis b i=.one v) :
    16*CometCore.weight L≤384*2^d := by
  have e := NovaCover.lengths L i
  rw [LimeProfile.singles,f] at e
  have g : sum3 (fun v => (restrictList L i v).length)=13 := by omega
  have m (v) := Mint.noUnit (LimeProfile.fixed (Shearwater.partial_even p) i v)
  have h := sum13 g m (fun v r => w (one_column f ⟨v,r.trans s.symm⟩))
  have t := Nat.mul_le_mul_left (2^d) h
  simp only [outlay,sum3,Nat.mul_add,Nat.mul_comm (2^d) 192] at t
  have k := children (all_prices d) p (by omega) i
  have a := LimeCore.twiceStar p i
  have u := LimeHue.splitWeight L i
  simp only [KiteFace.star,sum3] at a u
  have := k 0;have := k 1;have := k 2;omega

theorem rigidity (p : Twice A) (s : A.length=13)
    (g : 415*2^d<32*CometCore.weight A) : Panel A := by
  have h := minimal13 p s g
  cases d with
  | zero => exact fun i => Fin.elim0 i
  | succ d =>
    intro i
    by_cases x : total A (HaloAxis.flag i)=0
    · left;intro b m;obtain ⟨v,e⟩ := Mint.pairs x b m
      rw [e];rfl
    right
    apply Classical.byContradiction;intro w
    rw [Nat.pow_succ, Nat.mul_comm (2^d) 2,←Nat.mul_assoc] at g
    by_cases a : total A (HaloAxis.flag i)=A.length
    · have := pure_singles p s i a w;omega
    have f : total A (HaloAxis.flag i)<A.length := by
      have k := (OpalMerge.selected A i).1
      have b : (A.filter (fun b => decide (flag i b=1))).length≤A.length := List.length_filter_le _ _
      omega
    have := mixed h s i x f;omega

theorem gap13 (p : Twice A) (s : A.length=13)
    (w : ¬Panel A) : 32*CometCore.weight A≤415*2^d :=
  Nat.le_of_not_gt (fun u => w (rigidity p s u))

end Ternary.Wheatear
