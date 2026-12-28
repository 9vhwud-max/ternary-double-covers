import Ternary.WoodcockColours

/-! The mixed cuts at thirteen and the superadditive prices. -/
namespace Ternary.Woodcock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


open MintDual Shearwater
set_option maxHeartbeats 5800000

def test13 (x y z : Nat) : Bool :=
  if x≤13 ∧ y≤13 ∧ z≤13 ∧ x≠1 ∧ y≠1 ∧ z≠1 ∧ 13<x+y+z ∧ x+y+z+3≤26 then
    let f := 26-(x+y+z)
    let b := min ((13-f)/3) (min (limit 13 f x) (min (limit 13 f y) (limit 13 f z)))
    decide (basic f+(peak x+peak y+peak z)+16*b≤424)
  else true

theorem all13 : ∀ x y z : Fin 14, test13 x.val y.val z.val=true := by decide +kernel

theorem at13 {n x y z f b : Nat} (s : n=13) (l : 3≤f) (c : f<n)
    (u : 3*b+f≤n) (e : f+(x+y+z)=2*n)
    (p : RowOK n f b x) (q : RowOK n f b y) (r : RowOK n f b z) :
    basic f+(peak x+peak y+peak z)+16*b≤2*peak n := by
  subst n
  unfold RowOK at *
  have g : test13 x y z=true := all13 ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
  unfold test13 at g
  rw [ite_eq_left (by omega),show 26-(x+y+z)=f by omega] at g
  simp only [decide_eq_true_eq] at g
  rw [show peak 13=212 by decide]
  omega

theorem join_prices {x y z n : Nat} (s : n≤13)
    (a : x≠1) (b : y≠1) (c : z≠1) (l : x+y+z=n) :
    peak x+peak y+peak z≤peak n := by
  have v : ∀ x y z : Fin 14, x.val≠1 → y.val≠1 → z.val≠1 → x.val+y.val+z.val≤13 →
      peak x.val+peak y.val+peak z.val≤peak (x.val+y.val+z.val) := by decide +kernel
  subst n
  exact v ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ a b c s

end Ternary.Woodcock
