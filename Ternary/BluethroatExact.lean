import Ternary.BluethroatLevels

/-! Every positive overrun through thirteen costs precisely one quarter. -/
namespace Ternary.Bluethroat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

theorem arithmetic {T X m t n r : Nat} (p : 0<X) (l : 2≤m)
    (e : 2*X*n=T*(m*X+2*t)) (a : 16*t=(8*(m-2)+r)*X) :
    16*n+16*T=(16*m+r)*T := by
  have g : 8*m+(8*(m-2)+r)+16=16*m+r := by omega
  apply Nat.eq_of_mul_eq_mul_left p
  have u := congrArg (fun v => 8*v) e
  have w := congrArg (fun v => T*v) a
  rw [←g];grind

theorem panel_levels (h : Panel A) (p : Twice A) (e : 0<A.length)
    (s : A.length≤13) :
    ∃ r, r≤20 ∧ need r≤A.length-2 ∧
      16*CometCore.weight A+16*2^d=(16*A.length+r)*2^d := by
  obtain ⟨j,t,_,u,b⟩ := archive p h e
  obtain ⟨r,z,a,c⟩ := levels u s
  exact ⟨r,z,a,arithmetic (Nat.two_pow_pos j) u.min b c⟩

theorem jump {r : Nat} (l : r≤20) (e : need r≤11) : r≤13 ∨ r=16 ∨ r=20 :=
  (by decide +kernel : ∀ i : Fin 21, need i.val≤11 → i.val≤13 ∨
    i.val=16 ∨ i.val=20) ⟨r,by omega⟩ e

theorem shortfall (h : Panel A) (p : Twice A) (s : A.length≤13)
    (g : CometCore.weight A<2^d*A.length) :
    16*CometCore.weight A+3*2^d≤16*(2^d*A.length) := by
  have v : 0<A.length := by
    by_cases e : A.length=0
    · rw [e,Nat.mul_zero] at g;omega
    omega
  obtain ⟨r,z,a,c⟩ := panel_levels h p v s
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm A.length] at c
  rcases jump z (by omega) with q|rfl|rfl
  · have := Nat.mul_le_mul_right (2^d) q;omega
  · omega
  omega

theorem exact_excess (p : Twice A) (s : A.length≤13)
    (g : 2^d*A.length<CometCore.weight A) :
    A.length=13 ∧ 7≤d ∧ 4*CometCore.weight A=53*2^d := by
  have u : Wheatear.overrun A=1 := ite_eq_left g
  obtain ⟨l,h,_⟩ := Wheatear.costly p s u
  obtain ⟨j,t,y,v,_⟩ := archive p h (by omega)
  have := v.size_upper
  have w : 7≤d := by omega
  obtain ⟨r,z,a,c⟩ := panel_levels h p (by omega) s
  rw [l] at c
  rw [l,Nat.mul_comm] at g
  have q : 16<r := by
    apply Nat.lt_of_not_ge
    intro b
    have k := Nat.mul_le_mul_right (2^d) b
    rw [Nat.add_mul] at c;omega
  have e : r=20 := by have := jump z (by omega);omega
  rw [e] at c;exact ⟨l,w,by omega⟩

end Ternary.Bluethroat
