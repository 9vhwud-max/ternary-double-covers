import Ternary.BalanceSharedCorner

/-! Variation forces four identical labels and the two remaining labels. -/
namespace Ternary.BalanceShared
open Cycle Lift
set_option maxHeartbeats 8300000
set_option maxRecDepth 8306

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
theorem shape {W : Atlas d} {g : Tables d} {i j l : Fin d} {t u v : Six}
    (f : Full W) (c : Corner W g t i j u v) (m : Moves W g t i j l) :
    Shape W t u v l := by
  have s := agree c m
  have d1 (x : Hue) : x=W t l ∨ x=W u l ∨ x=W v l := by
    obtain ⟨w,rfl⟩ := f l x
    by_cases p : w=u
    · exact .inr (.inl (by rw [p]))
    by_cases q : w=v
    · exact .inr (.inr (by rw [q]))
    exact .inl (s w p q)
  obtain ⟨y,p,q⟩ := Rosejay.third (W t l) (W u l)
  obtain ⟨z,b,k⟩ := Rosejay.third (W t l) (W v l)
  have := d1 y
  have := d1 z
  exact ⟨s,by grind,by grind,by grind⟩

theorem duo {W : Atlas d} {g : Tables d} {i j l : Fin d} {t u v : Six}
    (c : Corner W g t i j u v)
    (m : Shape W t u v l) (x : Colors d) :
    read3 W g i j l u x=read3 W g i j l t x ∧
    read3 W g i j l v x=read3 W g i j l t x := by
  have a := basic c (put x l (W t l))
  have b := basic c (put x l (W u l))
  have e := basic c (put x l (W v l))
  have y := TagRelation.same_letter W g i j v x l m.b m.c
  have z := TagRelation.same_letter W g i j u x l m.a (Ne.symm m.c)
  constructor
  · rw [compare W g i j l u x m.a,compare W g i j l t x (Ne.symm m.a)]
    omega
  rw [compare W g i j l v x m.b,compare W g i j l t x (Ne.symm m.b)]
  omega

end Ternary.BalanceShared
