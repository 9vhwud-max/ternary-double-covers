import Ternary.BalanceDefectQuiet

/-! All exterior bends cancel on the common input. -/
namespace Ternary.BalanceSlice
open Cycle Lift
set_option maxHeartbeats 8350000
set_option maxRecDepth 8356

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open TagExterior (value plane)
open Bronzejay (Balanced Twice pair_only)
open Clayjay (Thin Avoid Block)
open Limetail (Match banned distinct)
open TagPairs (occ)
open TagAssign (piece inj)
open TagMass (total)
open TagFlat (Synchronized)
open TagRelation (Moves Shape same_letter)
open TagChoice (third read3 compare)
open TagRank (Locked)
open TagSymmetry (Exclusive)
open TagMap (Triple)
open TagInduction (cube base floor_one)
open TagCritical (Apart)
open TagFamily (Pinned)
open BalanceExterior (Local)
open BalancePolar (Silent)
open BalanceShared (Corner same shape duo)
open BalanceZero (exclusive locked)
open BalanceWeight (mix freeze faces Outside)
open TagFormula (costs fill)
open TagAngle (Linear)
open Fernjay (erase mirror)
open Sandjay (along)
def Frame (W : Atlas d) (i j l : Fin d) (E : Bits d) :=
  ∀ p, Apart i j l p → E p=false → Twice (fun t => W t p)

theorem frozen {W : Atlas d} {g : Tables d} {E : Bits d} {p q : Fin d}
    (x : Colors d) (e : E p=true ∨ E q=true) (n : p≠q) (y : Bits d) :
    bend (total (faces W g E x)) p q y=0 := by
  rcases e with m|m
  · simp only [bend,slope,BalanceDefect.zero x m,Int.sub_self]
  unfold bend slope
  rw [swap _ (Ne.symm n),swap _ (Ne.symm n),swap _ (Ne.symm n),swap _ (Ne.symm n)]
  simp only [BalanceDefect.zero x m,Int.sub_self]

theorem outer {W : Atlas d} {g : Tables d} {E : Bits d} {i j l p q : Fin d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (a : Triple W g i j l) (v : Frame W i j l E) (x : Colors d)
    (b : Apart i j l p) (c : Apart i j l q) (e : p≠q) (y : Bits d) :
    bend (total (faces W g E x)) p q y=0 := by
  cases u : E p
  · cases w : E q
    · have m : Local W p q := ⟨v p b u,v q c w⟩
      exact BalancePolar.quiet (BalanceDefect.exact_faces h E x) m
        (BalanceDefect.silent_faces x u w (BalanceLight.quiet f h n a b c m)) y
    exact frozen x (.inr w) e y
  exact frozen x (.inl u) e y

end Ternary.BalanceSlice
