import Ternary.BitternBill

/-! The price progression of a labelled four-axis section, allowing arbitrary point count. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price)
variable {A : List (Box 4)} {i j k l : Fin 4}
/-- A section records also the number of points, not only lines and pairs. -/
structure Seat where
  n : Nat
  x : Ten

def bill (s : Seat) := 7*s.n+price s.x

def sample (A : List (Box 4)) (i j k l : Fin 4) : Seat :=
  ⟨C A 0,label A i j k l⟩

def more : List Seat :=
 [⟨2,⟨0,0,0,0,0,0,4,4,0,0⟩⟩,
  ⟨2,⟨0,0,0,0,0,4,0,0,4,0⟩⟩,
  ⟨2,⟨0,0,0,0,4,0,0,0,0,4⟩⟩,
  ⟨4,⟨0,0,0,3,0,0,0,0,0,0⟩⟩,
  ⟨4,⟨0,0,3,0,0,0,0,0,0,0⟩⟩,
  ⟨4,⟨0,3,0,0,0,0,0,0,0,0⟩⟩,
  ⟨4,⟨3,0,0,0,0,0,0,0,0,0⟩⟩,
  ⟨6,⟨0,0,0,0,0,0,0,0,0,1⟩⟩,
  ⟨6,⟨0,0,0,0,0,0,0,0,1,0⟩⟩,
  ⟨6,⟨0,0,0,0,0,0,0,1,0,0⟩⟩,
  ⟨6,⟨0,0,0,0,0,0,1,0,0,0⟩⟩,
  ⟨6,⟨0,0,0,0,0,1,0,0,0,0⟩⟩,
  ⟨6,⟨0,0,0,0,1,0,0,0,0,0⟩⟩]

def bank := more ++ Albatross.catalog.map (fun x => Seat.mk 0 x)

def alike (x y : Seat) := (x.n==y.n) && identical x.x y.x

theorem alike_iff {x y : Seat} : alike x y=true ↔ x=y := by
  cases x; cases y
  simp [alike,identical_iff]

def hall (n : Nat) (x : Ten) :=
  Xylem.spare n x.a x.b x.e x.c x.f x.d x.g &&
  Xylem.spare n x.b x.a x.e x.c x.h x.d x.i &&
  Xylem.spare n x.c x.a x.f x.b x.h x.d x.j &&
  Xylem.spare n x.d x.a x.g x.b x.i x.c x.j

theorem first_row (h : Double A) (f : Joint.Frame i j k l) :
    Xylem.spare (C A 0) (Xi A i) (Xi A j) (Xij A i j)
      (Xi A k) (Xij A i k) (Xi A l) (Xij A i l)=true := by
  have u := Wren.row_price h i
  rw [four_sum f] at u
  obtain ⟨ij,ik,il,_⟩ := f
  simp only [Wren.tariff,ij,ik,il,ite_true,ite_false] at u
  apply decide_eq_true; omega

theorem rows (h : Double A) (f : Joint.Frame i j k l) :
    hall (C A 0) (label A i j k l)=true := by
  have ⟨ij,ik,il,jk,jl,kl,_⟩ := f
  have u := first_row h f
  have v := first_row h (Zinc.frame_intro ij.symm jk jl ik il kl)
  have w := first_row h (Zinc.frame_intro ik.symm jk.symm kl ij il jl)
  have z := first_row h (Zinc.frame_intro il.symm jl.symm kl.symm ij ik jk)
  simp only [Xij_symm A j i,Xij_symm A k i,Xij_symm A l i,
    Xij_symm A k j,Xij_symm A l j,Xij_symm A l k] at v w z
  simp only [hall,Bool.and_eq_true]
  exact ⟨⟨⟨u,v⟩,w⟩,z⟩

def valid (s : Seat) :=
  let a := s.n
  let x := s.x
  if 2<a then hall a x else
  Zinc.filter a x.a x.b x.c x.d x.e x.f x.g x.h x.i x.j

theorem valid_sample (h : Double A) (f : Joint.Frame i j k l) :
    valid (sample A i j k l)=true := by
  by_cases e : 2<C A 0
  · simpa only [valid,sample,e,ite_true] using rows h f
  simpa only [valid,sample,e,ite_false,label] using Zinc.allowed h (by omega) f

theorem sample_bill (A : List (Box 4)) (f : Joint.Frame i j k l) :
    bill (sample A i j k l)=7*C A 0+6*C A 1+4*C A 2 := by
  simp only [bill,sample,price,(labelled A f).1,(labelled A f).2,Nat.add_assoc]

theorem scale (h : Double A) (f : Joint.Frame i j k l) :
    ∃ e, bill (sample A i j k l) = 46+8*e := by
  have u := Yarrow.first_three h
  have v := volume h
  rw [Yarrow.sum4] at v
  change 1*C A 0+2*C A 1+4*C A 2+8*C A 3+16*C A 4=162 at v
  rw [sample_bill A f]
  exact ⟨(7*C A 0+6*C A 1+4*C A 2-46)/8,by omega⟩

end Ternary.Canary
