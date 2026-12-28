import Ternary.WheatearChoice

/-! Locate the two actual indices in a near-saturating thirteen-box list. -/
namespace Ternary.Wheatear
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Woodcock

open MintDual

theorem find_row {n f : Nat} {p q m : Fin 3 → Nat}
    (s : n=13) (w : 3≤f ∧ f<n)
    (a : ∀ v, p v+m v+f=n+q v) (l : sum3 q=f) (e : f+sum3 m=2*n)
    (k : f=3 → ∀ v, q v=1) (z : ∀ v, m v≤n ∧ m v≠1) :
    ∃ u v, v≠u ∧ Cases (m u) (p v) (basic f+outlay m+16*p v) := by
  obtain ⟨u,v,b,j,r⟩ := cross_choice a l e k
  refine ⟨_,_,b,?_⟩
  rw [j]
  apply decrease _ r
  subst n
  have x := z 0;have y := z 1;have g := z 2
  unfold sum3 at e
  have h : matrix (m 0) (m 1) (m 2)=true :=
    rows ⟨m 0,by omega⟩ ⟨m 1,by omega⟩ ⟨m 2,by omega⟩
  unfold matrix at h
  rw [ite_eq_left (by omega),show 26-(m 0+m 1+m 2)=f by omega] at h
  exact of_decide_eq_true h

theorem minimal13 (p : Twice A) (s : A.length=13)
    (g : 415*2^d<32*CometCore.weight A) : Minimal A := by
  refine ⟨p,fun B P l r => ?_⟩
  have u : Twice B := fun t => by have := p t;have := r t;omega
  have a := Shearwater.replacement r
  have b := (Shearwater.twelve d B u (by omega)).1
  have t := Nat.mul_le_mul_left (2^d) (show B.length+P.length≤12 by omega)
  rw [Nat.mul_add,Nat.mul_comm _ 12] at t
  omega

theorem locate (h : Minimal L) (s : L.length=13)
    (i : Fin (d+1)) (x : total L (HaloAxis.flag i)≠0)
    (l : total L (HaloAxis.flag i)<L.length) :
    ∃ u v, v≠u ∧ Cases (restrictList L i u).length (hue L i v).length
      (basic (total L (HaloAxis.flag i))+outlay (fun j => (restrictList L i j).length)
        +16*(hue L i v).length) := by
  have p := Shearwater.partial_even h.1
  have e := NovaCover.lengths L i
  rw [LimeProfile.singles] at e
  have z := Mint.noUnit (LimeFree.evenSingles p i)
  rw [LimeProfile.singles] at z
  have a := not_two h i
  refine find_row s ⟨by omega,l⟩ (LimeProfile.balance L i) (classLength L i) e
    (coloured h i) (fun v => ⟨?_,Mint.noUnit (LimeProfile.fixed p i v)⟩)
  unfold restrictList;rw [List.length_map];apply List.length_filter_le

end Ternary.Wheatear
