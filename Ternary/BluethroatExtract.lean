import Ternary.BluethroatFactor

/-! The complete all-pair spectrum after stripping fixed singleton columns. -/
namespace Ternary.Bluethroat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

theorem pure_weight (p : Twice A) :
    CometCore.weight A=CometCore.bill A := by
  rw [CometCore.weight,funext (Greylag.same_bit p)];rfl

theorem extract (p : Twice A) (h : Panel A) :
    ∃ j, j≤d ∧ ∃ G : List (Box j), Pure G ∧ Twice G ∧ G.length=A.length ∧
      2^j*CometCore.weight A=2^d*CometCore.bill G := by
  induction d with
  | zero =>
    exact ⟨0,Nat.le_refl _,A,fun _ _ => trivial,p,rfl,by rw [pure_weight p]⟩
  | succ n ih =>
    rcases split_panel h with z|⟨i,v,g⟩
    · exact ⟨_,Nat.le_refl _,A,z,p,rfl,by rw [pure_weight p]⟩
    obtain ⟨j,r,G,a,f,e,t⟩ := ih (Shearwater.fixed_twice p i v) (keep_panel h i v)
    refine ⟨j,by omega,G,a,f,e.trans (letter_length g),?_⟩
    rw [factor g,Nat.mul_left_comm,t,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm 2 (2^n)]

theorem archive (p : Twice A) (h : Panel A) (ne : 0<A.length) :
    ∃ j t, j≤d ∧ Tilia.Atlas j A.length t ∧
      2*2^j*CometCore.weight A=2^d*(A.length*2^j+2*t) := by
  obtain ⟨j,r,G,a,f,e,t⟩ := extract p h
  obtain ⟨u,b,g⟩ := Tilia.profile a f (by omega)
  rw [e] at b g
  refine ⟨j,u,r,b,?_⟩
  rw [←g,Nat.mul_assoc,t,Nat.mul_left_comm]

end Ternary.Bluethroat
