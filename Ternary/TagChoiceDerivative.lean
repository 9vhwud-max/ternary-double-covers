import Ternary.TagRelationShape

/-! Third differences along a moving axis. -/
namespace Ternary.TagChoice
open Cycle Lift
set_option maxHeartbeats 7830000
set_option maxRecDepth 7836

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

/-- Signed difference of the signed two-axis differences. -/
def third (f : Bits d → Nat) (i j l : Fin d) (x : Bits d) : Int :=
  bend f i j (put x l true)-bend f i j (put x l false)

def read3 (W : Atlas d) (g : Tables d) (i j l : Fin d) (t : Six) (x : Colors d) :=
  third (g t) i j l (observe (W t) x)

theorem compare (W : Atlas d) (g : Tables d) (i j l : Fin d) (t : Six) (x : Colors d)
    {a : Hue} (n : a≠W t l) :
    read3 W g i j l t x=value W g i j (put x l (W t l)) t-value W g i j (put x l a) t := by
  simp only [read3,third,value,see_edit,n,decide_false,decide_true]

theorem duo {W : Atlas d} {g : Tables d} {i j l : Fin d} {t u v : Six}
    (h : Exact W g) (r : Link W g t i j) (c : DoubleCell W t i j u v)
    (m : Shape W t u v l) (x : Colors d) :
    read3 W g i j l u x=read3 W g i j l t x ∧
    read3 W g i j l v x=read3 W g i j l t x := by
  have a := paired h r c (put x l (W t l))
  have b := paired h r c (put x l (W u l))
  have e := paired h r c (put x l (W v l))
  have y := TagRelation.same_letter W g i j v x l m.b m.c
  have z := TagRelation.same_letter W g i j u x l m.a (Ne.symm m.c)
  constructor
  · rw [compare W g i j l u x m.a,compare W g i j l t x (Ne.symm m.a)]
    omega
  rw [compare W g i j l v x m.b,compare W g i j l t x (Ne.symm m.b)]
  omega

end Ternary.TagChoice
