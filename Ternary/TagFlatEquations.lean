import Ternary.TagFlatSquare

/-! Compare every corner with the same pair of slots. -/
namespace Ternary.TagFlat
open Cycle Lift
set_option maxHeartbeats 8030000
set_option maxRecDepth 8036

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
theorem off {W : Atlas d} {i j : Fin d} {a b : Hue} {u v : Six}
    (t : Synchronized W i j a b u v) (s : Six) (m : s≠u) (n : s≠v) :
    W s i≠a ∧ W s j≠b :=
  ⟨fun h => ((t.row s).mp h).elim m n,fun h => ((t.col s).mp h).elim m n⟩

theorem equation {W : Atlas d} {g : Tables d} (c : Exact W g) (h : Balanced W)
    {i j : Fin d} {a b : Hue} {u v : Six}
    (p : Block (occ W i j) a b) (t : Synchronized W i j a b u v)
    (s : Six) (m : s≠u) (n : s≠v) (x : Colors d) :
    value W g i j x u+value W g i j x v+value W g i j x s=0 := by
  let f := TagTally.delta W g i j x a b (W s i) (W s j)
  obtain ⟨r,z⟩ := off t s m n
  have e : int6 f=0 := TagTally.zero c i j x _ _ _ _
  have e1 : f u=value W g i j x u := Skyjay.direct _ _ _ _ _ _ _ _ _
    ((t.row _).mpr (.inl rfl)) ((t.col _).mpr (.inl rfl)) r z
  have e2 : f v=value W g i j x v := Skyjay.direct _ _ _ _ _ _ _ _ _
    ((t.row _).mpr (.inr rfl)) ((t.col _).mpr (.inr rfl)) r z
  have e3 : f s=value W g i j x s := Skyjay.reverse _ _ _ _ _ _ _ _ _ rfl rfl r z
  have q (y : Six) (k : y≠u) (l : y≠v) (o : y≠s) : f y=0 :=
    Skyjay.cancel _ _ _ _ _ _ _ _ _ (off t y k l).1 (off t y k l).2
      (fun w => o (lone h p r z w.1 w.2))
  rwa [three t.ne (Ne.symm m) (Ne.symm n) f q,e1,e2,e3] at e

end Ternary.TagFlat
