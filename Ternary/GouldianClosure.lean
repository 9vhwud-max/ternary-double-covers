import Ternary.GouldianMinimum

/-! Equality at three forces all four cuts to be occupied. -/
namespace Ternary.Gouldian
open Lower Chart
set_option maxHeartbeats 4770000
set_option maxRecDepth 4776

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}

theorem three_heads (h : Solid (d:=d+1) [(s,a),(t,b),(u,c)])
    (e : EvenTails (d:=d) [(s,a),(t,b),(u,c)]) : s≠t ∧ s≠u ∧ t≠u := by
  have f (p : Point d) : (hit a p+hit b p+hit c p)%2=0 := by
    have r : (hit a p+(hit b p+(hit c p+0)))%2=0 := e p
    omega
  have aux (v : Side) (i : Fin 3) (p : Point d) :
      (v.hit i*hit a p+v.hit i*hit b p)%2=v.hit i*hit c p ∧
      (v.hit i*hit a p+v.hit i*hit c p)%2=v.hit i*hit b p ∧
      (v.hit i*hit b p+v.hit i*hit c p)%2=v.hit i*hit a p := by
    have := f p
    have := CometCore.hitBit a p
    have := CometCore.hitBit b p
    have := CometCore.hitBit c p
    rcases side_bit v i with r|r
    · simp [r]
    simp only [r,Nat.one_mul]
    exact ⟨by omega,by omega,by omega⟩
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact h.no_box (.refl _) (s,c) (fun ⟨i,p⟩ => (aux s i p).1)
  · rintro rfl
    exact h.no_box ((List.Perm.swap _ _ _).cons _) (s,b) (fun ⟨i,p⟩ => (aux s i p).2.1)
  rintro rfl
  exact h.no_box ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))
    (t,a) (fun ⟨i,p⟩ => (aux t i p).2.2)

theorem reaches (s : Side) (f : (s,a)∈G) (e : port s y=true) :
    0<orders G y := by
  have v : (s,a)∈group G y := List.mem_filter.mpr ⟨f,e⟩
  exact List.length_pos_of_mem v

theorem force_all (h : CometCore.Twice G) (z : Solid G) (q : orders G x=3)
    (y : Option (Fin 3)) : 0<orders G y := by
  have e := tails h x
  have i : Solid (group G x) := z.select _
  have m : ∀ b∈group G x, b∈G ∧ port b.1 x=true := fun _ w => List.mem_filter.mp w
  unfold orders at q
  generalize group G x=R at *
  match R with
  | [(s,a),(t,b),(u,c)] =>
    obtain ⟨w,j⟩ := m (s,a) (.head _)
    obtain ⟨v,k⟩ := m (t,b) (.tail _ (.head _))
    obtain ⟨r,l⟩ := m (u,c) (.tail _ (.tail _ (.head _)))
    obtain ⟨f,g,n⟩ := three_heads i e
    rcases through s t u x y j k l f g n with p|p|p
    · exact reaches s w p
    · exact reaches t v p
    exact reaches u r p
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at q

end Ternary.Gouldian
