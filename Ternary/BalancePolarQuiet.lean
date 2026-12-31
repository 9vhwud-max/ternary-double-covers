import Ternary.BalancePolarMissing

/-! A local square equation and the criterion for a silent pair. -/
namespace Ternary.BalancePolar
open Cycle Lift
set_option maxHeartbeats 8290000
set_option maxRecDepth 8296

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
open TagObstruction (joint)
open BalanceWeight (mix freeze faces Outside)
open BalanceExterior (Local)
open TagMass (reduce difference)
theorem equation {W : Atlas d} {g : Tables d} (c : Exact W g) {i j : Fin d}
    (h : Local W i j) {a b : Hue} {u v : Six}
    (p : Block (occ W i j) a b) (t : Synchronized W i j a b u v)
    (s : Six) (m : s≠u) (n : s≠v) (x : Colors d) :
    value W g i j x u+value W g i j x v+value W g i j x s=0 := by
  let f := TagTally.delta W g i j x a b (W s i) (W s j)
  obtain ⟨r,z⟩ := TagFlat.off t s m n
  have e : int6 f=0 := TagTally.zero c i j x _ _ _ _
  have e1 : f u=value W g i j x u := Skyjay.direct _ _ _ _ _ _ _ _ _
    ((t.row _).mpr (.inl rfl)) ((t.col _).mpr (.inl rfl)) r z
  have e2 : f v=value W g i j x v := Skyjay.direct _ _ _ _ _ _ _ _ _
    ((t.row _).mpr (.inr rfl)) ((t.col _).mpr (.inr rfl)) r z
  have e3 : f s=value W g i j x s := Skyjay.reverse _ _ _ _ _ _ _ _ _ rfl rfl r z
  have q (y : Six) (k : y≠u) (l : y≠v) (o : y≠s) : f y=0 :=
    Skyjay.cancel _ _ _ _ _ _ _ _ _ (TagFlat.off t y k l).1 (TagFlat.off t y k l).2
      (fun w => o (BalanceExterior.lone h p r z w.1 w.2))
  rwa [three t.ne (Ne.symm m) (Ne.symm n) f q,e1,e2,e3] at e

def Silent (W : Atlas d) (g : Tables d) (i j : Fin d) :=
  ∀ a b u v, Block (occ W i j) a b → Synchronized W i j a b u v →
    ∀ x, joint W g i j u v x=0

theorem quiet {W : Atlas d} {g : Tables d} (c : Exact W g)
    {i j : Fin d} (h : Local W i j) (z : Silent W g i j) (y : Bits d) :
    bend (total g) i j y=0 := by
  rcases BalanceExterior.dichotomy h with m|⟨a,b,p⟩
  · exact missing c h m y
  obtain ⟨u,v,t⟩ := BalanceExterior.sync h p
  have e := z a b u v p t
  have k : ∀ s, s≠u → s≠v → bend (g s) i j y=0 := by
    intro s l n
    apply TagSplit.single (W:=W)
    intro x
    have a1 := equation c h p t s l n x
    have a2 := e x
    unfold joint at a2
    omega
  rw [difference,two t.ne _ k]
  exact TagSplit.to_bits (W:=W) e y

end Ternary.BalancePolar
