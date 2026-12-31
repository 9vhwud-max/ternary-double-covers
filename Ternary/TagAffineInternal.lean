import Ternary.TagFormulaPrice

/-! Cube costs do not depend on any of the three summed bits. -/
namespace Ternary.TagAffine
open Cycle Lift
set_option maxHeartbeats 7930000
set_option maxRecDepth 7936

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
open TagBlock (Link)
open TagExterior (Square value plane)
open TagGap (DoubleCell)
open TagSymmetry (opposite paired Solo Exclusive)
open TagRelation (Moves Shape)
open TagChoice (third read3 signs determined)
open TagRank (Locked)
open TagHeavy (active_point four_plus extra)
open TagMap (Triple)
open Sandjay (along)
open TagInduction (cube scale floor_one base weight cube_pay square_pay)
open TagCritical (Apart move2)
open TagFamily (Pinned)
open TagFormula (costs)
theorem unchanged (f : Bits d → Nat) {i j l p : Fin d} (m : ¬Apart i j l p)
    (x : Bits d) (a b : Bool) :
    cube f i j l (put x p a)=cube f i j l (put x p b) := by
  rw [←TagFormula.size,←TagFormula.size]
  apply congrArg (area (n:=3))
  funext y
  apply congrArg f
  funext k
  unfold TagFormula.fill put
  by_cases u : k=i
  · simp [u]
  by_cases v : k=j
  · simp [v]
  by_cases w : k=l
  · simp [w]
  have z : k≠p := by intro e; subst k; exact m ⟨u,v,w⟩
  simp [z]

theorem internal (f : Bits d → Nat) {i j l p q : Fin d}
    (m : ¬Apart i j l p ∨ ¬Apart i j l q) (n : p≠q) (x : Bits d) :
    bend (cube f i j l) p q x=0 := by
  rcases m with m|m
  · simp only [bend,slope,unchanged f m _ true false,Int.sub_self]
  unfold bend slope
  rw [swap _ (Ne.symm n),swap _ (Ne.symm n),swap _ (Ne.symm n),swap _ (Ne.symm n)]
  simp only [unchanged f m _ true false,Int.sub_self]

end Ternary.TagAffine
