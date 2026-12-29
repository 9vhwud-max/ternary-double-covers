import Ternary.WhiteeyeEight

/-! A disjoint array of triangular witnesses of order four to the dimension divided by the dimension. -/
namespace Ternary.Whiteeye
open Lower Chart
set_option maxHeartbeats 3570000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird
variable {R : Nat → Nat → Prop} {Z : List (Window d)}
open Flyeater
variable {q₀ w₀ w s m a : Nat}
open Thrush
variable {n t : Nat}
theorem packing8 (y : d=7+k) (n : 3≤k) (p : Double A) (t : A.length≤2^d) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=8 ∧
      ∀ Q : List (Box d), ∃ Z : List (Window d),
      Banks A [] Q [] (quota k Q.length) J Z ∧ Z.Nodup ∧ Z.length=8*quota k Q.length := by
  obtain ⟨J,s,e,v⟩ := dense8 y n p t
  refine ⟨J,s,e,?_⟩
  intro Q
  obtain ⟨Z,l,h,a⟩ := simultaneous v (Q:=Q) (n:=quota k Q.length) (fun _ m => reach m)
  exact ⟨Z,l,h,by rw [a,e]⟩

theorem growth (n : 0<k) : 4*4^k+16*3^k ≤ k*quota k 0 := by
  have e := Nat.div_add_mod (mass1 k-1) k
  have l := Nat.mod_lt (mass1 k-1) n
  change mass1 k ≤ _
  simp only [quota,Nat.mul_zero,Nat.sub_zero,Nat.mul_add,Nat.mul_one]
  omega

theorem numbers : (quota 3 0,quota 3 10,quota 4 0,quota 5 0)=(230,70,580,1597) ∧
    Region 3 2 (mass2 3) 15 0 := by unfold Region;decide +kernel

end Ternary.Whiteeye
