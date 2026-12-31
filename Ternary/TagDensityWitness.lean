import Ternary.TagProfileCriterion

/-! Two incompatible squares at the same axis read all three letters. -/
namespace Ternary.TagDensity
open Cycle Lift
set_option maxHeartbeats 7750000
set_option maxRecDepth 7756

open Rustywing (Hue)
open Snowjay (word)
open Swiftjay (cell)
open Wrenjay (Sees Separates)
open Clayjay (Thin Block)
open Stonjay (projection)
open Birchjay (Sparse)
open Darkjay (Lock)
variable {d : Nat}
open TagWords (Flat Fixed Common)
open TagProfile (Reads)

/-- A tag pair with first coordinate c in the first square has a fixed
value on the third coordinate, by the other lock. -/
theorem first {L : List (Box d)} {i j k : Fin d} {a b c e : Hue}
    (u : Lock L i k c e)
    (r : a≠c) : Fixed L i j a b k e := by
  exact ⟨c,_,Ne.symm r,Rainjay.away b false,
    fun _ w => (u _ w.1).mp (congrArg Prod.fst w.2)⟩

theorem fixed_row {L : List (Box d)} {i j k : Fin d} {a b c e : Hue}
    (s : Block (projection L i j) a b) (u : Lock L i k c e)
    (r : a≠c) {y : Hue} (p : y≠b) :
    projection L j k y e := by
  obtain ⟨f,l,m,n⟩ := s _ _ (Ne.symm r) p
  exact ⟨f,l,n,(u f l).mp m⟩

theorem second {L : List (Box d)} {i j k : Fin d} {a b c e : Hue}
    (h : Sparse L) (s : Block (projection L i j) a b)
    (t : Block (projection L i k) c e) (r : a≠c)
    {z : Hue} (q : z≠e) :
    Fixed L i j a b k z := by
  have u := Birchjay.sync (h i k) t
  have v := Birchjay.sync (h i j) s
  obtain ⟨x,p,m⟩ := Rosejay.third a c
  obtain ⟨f,g,n,o⟩ := t _ _ m q
  let y := word f j
  have w : y≠b := fun eq => p (n.symm.trans ((v f g).mpr eq))
  obtain ⟨l,d1⟩ := (h j k).1 y
  have r1 : e≠l := fun eq => d1 (eq ▸ fixed_row s u r w)
  have r2 : z≠l := fun eq => d1 ⟨f,g,rfl,o.trans eq⟩
  refine ⟨x,y,p,w,?_⟩
  intro b1 b2
  have n1 : word b1 k≠e :=
    fun eq => m ((congrArg Prod.fst b2.2).symm.trans ((u _ b2.1).mpr eq))
  have n2 : word b1 k≠l :=
    fun eq => d1 ⟨b1,b2.1,congrArg Prod.snd b2.2,eq⟩
  exact TagWords.same_third _ _ _ _ r1 n1 n2 q r2

end Ternary.TagDensity
