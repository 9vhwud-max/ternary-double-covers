import Ternary.TawnyeyeSparse

/-! Counting occurrences on two axes without a three-axis clean panel. -/
namespace Ternary.Moorhen
open Lower Chart
set_option maxHeartbeats 5870000
set_option maxRecDepth 5876

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {x y a t : Ink}

def square (v : Window d) (i j : Fin d) (a b : Ink) :=
  child (child v j b) i a

def half2 (L : List (Box d)) (v : Window d) (i j : Fin d) : Map2 :=
  fun a b => countAt L (square v i j a b)/2

theorem face_inside (v : Window d) (i j : Fin d) (a b : Ink) :
    shares [i,j] v (square v i j a b) :=
  ((same [i,j] v).update (i:=j) (by simp) _).update (i:=i) (by simp) _

theorem stamp_pair (ij : i≠j) (v : Window d) (a b : Ink) :
    stamp [i,j] v (triple i j a b b) = square v i j a b := by
  have ji : j.val≠i.val := fun e => ij (Fin.ext e.symm)
  simp [stamp,square,triple,ji]

theorem raw (h : Double L) (v : Window d) (i j : Fin d) (a b : Ink) :
    countAt L (square v i j a b)=2*half2 L v i j a b := by
  have e : countAt L (square v i j a b)%2=0 := even_units h _
  unfold half2; omega

theorem row_read (h : Double L) (ij : i≠j) (f : Firm L [i,j] v) (a b : Ink) :
    2*half2 L v i j a b =
      pairs2 (rows [i,j] v L) (fun _ => 1) (fun w => w i.val) (fun w => w j.val) a b := by
  have hp : Common L [i,j] v := from_panel
    (fun y hy e he r hr => clean_pair (f.1 r hr) hr hy he)
    (List.Subset.refl _) (same [i,j] v)
  have ji : j.val≠i.val := fun e => ij (Fin.ext e.symm)
  rw [←raw h,←stamp_pair ij,←frequency hp]
  unfold FiberPair.freq pairs2
  apply congrArg
  funext w
  by_cases p : w i.val=a <;> by_cases q : w j.val=b <;>
    simp [names,FiberPair.hitOn,triple,ji,allow,p,q]

theorem two_plane (h : Double L) (ij : i≠j) (f : Firm L [i,j] v) :
    Plane (half2 L v i j) := by
  apply to_plane _ (row_read h ij f)
  intro a b
  have e := f.2 _ (face_inside v i j a b)
  rw [raw h] at e
  omega

end Ternary.Moorhen
