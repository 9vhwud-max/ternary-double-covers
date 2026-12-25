import Ternary.EgretKinds

/-! Record the exact total and the two possible improvements at the two-line centre. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
abbrev cost (A : List (Box 6)) (i : Fin 6) := lineSum A Petrel.price i
abbrev rows (A : List (Box 6)) (i : Fin 6) (v : Z) := C (restrictList A i v) 2
abbrev col (A : List (Box 6)) (i : Fin 6) (v : Z) := Myrtle.first A i v

theorem bill3 (A : List (Box 6)) (i : Fin 6) (wv : w≠v) (uv : u≠v) (wu : w≠u) :
    cost A i = 3*(rows A i v+rows A i w+rows A i u)+4*(col A i v+col A i w+col A i u) := by
  unfold cost lineSum
  rw [perm3 _ wv uv wu]
  simp only [Petrel.price,col,Myrtle.first,sumY,rows]
  omega

theorem odd3 (F : Fork A r s) (x : Xi A i=0) (v : Z) :
    (col A i v=3 → 8≤rows A i v ∧ rows A i v%2=0) ∧
    (col A i v=5 → 7≤rows A i v ∧ rows A i v%2=1) ∧
    (col A i v=7 → 4≤rows A i v ∧ rows A i v%2=0) := by
  have h := restrict_double F.double i v
  have z := F.source x v
  rw [Harrier.src] at z
  have t := free h z
  have a := Hazel.mod32 h
  unfold col Myrtle.first rows
  rw [sumY]
  unfold Petrel.price at t
  omega

theorem total6 (F : Fork A r s) (f : Frame r s i j a b) (t : C A 3=19) :
    cost A r + cost A s + cost A i + cost A j + cost A a + cost A b = 666 := by
  rw [← f.sum]
  have he : sumI (cost A) = sumCuts Petrel.price A := rfl
  rw [he,(rates F.double).1,F.b,t]
  have := F.c
  omega

theorem lowerCentre (F : Fork A r s) :
    (spoke A r=4 → 116≤cost A r) ∧ (spoke A r=8 → 118≤cost A r) := by
  obtain ⟨v,w,u,a,b,c,z,d,e,x,y,t,m,n⟩ := F.lower
  have p := F.unit w d m
  have q := F.unit u e n
  have f := F.middle w
  have hh : 2*Myrtle.first A r w=spoke A r := by omega
  rw [Harrier.src] at z d e
  simp only [Myrtle.first,sumY] at x y t hh
  have m1 := (free (restrict_double F.double r v) z).2.2.1
  have m2 := simple (restrict_double F.double r w) d p
  have m3 := simple (restrict_double F.double r u) e q
  unfold cost lineSum
  rw [perm3 _ a b c]
  unfold Petrel.price
  omega

end Ternary.Egret
