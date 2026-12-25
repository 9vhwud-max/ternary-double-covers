import Ternary.OuzelStem

/-! Three parallel lines, eleven pairs and twenty triples need rank four at least 26. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {A : List (Box 6)} {i j k l r s : Fin 6}

open Hazel Ibis Harrier Myrtle Dipper

variable {o : Fin 6 → Z}

theorem lines (h : Double A) (a : C A 0=0) (b : C A 1=3) (c : C A 2=11)
    (t : C A 3=20) : 26≤C A 4 := by
  obtain ⟨s,u,v⟩ := star h a b
  obtain ⟨o,P⟩ := getHub h a b u v
  have F : Peak A s o := ⟨P,c,t⟩
  obtain ⟨r,H⟩ := F.arms (Osprey.positive F)
  obtain ⟨i,ir,is',_⟩ := Dipper.outside r s r s
  obtain ⟨j,k,l,D,x,y⟩ := H.layout ir is'
  have M : Frame A i j k l r s :=
    ⟨D,x,y,P.rest,Or.inl ⟨a,b,c,P.center,H.stem⟩⟩
  have g : StarOrZero A := by
    intro w
    by_cases e : w=s
    · subst w; exact Or.inr ⟨o,P⟩
    · exact Or.inl (P.rest w e)
  have B : Seed A :=
    ⟨h,t,no_points a,g,fun {_ _ _} q e => H.unique q e,fun {_ _ _} e n => F.five e n⟩
  have E := M.early B (old_three H D x) (old_three H D.swap y) (stem_high H)
  exact M.reserve B E (star_soft H)

end Ternary.Ouzel
