import Ternary.BitternMatching

/-! All five sections on the same labels, including the exceptional letter of each. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (honest Join actual outside inside price focus second_frame card1 card2)
open Zinc (Five Keeps)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
variable {L : List (Box 5)} {A : List (Box 6)} {s i j k l : Fin 5}
structure Bare (L : List (Box 5)) : Prop where
  double : Double L
  points : C L 0=2
  rest : ∀ i, Xi L i=0

theorem bare (h : Double L) (a : C L 0=2) (b : C L 1=0) : Bare L := by
  refine ⟨h,a,?_⟩
  intro i
  obtain ⟨j,k,l,s,fr,_⟩ := Albatross.sort L i
  have v := sum_Xi L
  rw [Zinc.five_sum fr] at v
  omega

theorem rule (H : Bare L) (fr : Five s i j k l) :
    gate (outside L j k l s) (inside L i j k l s)=true := by
  obtain ⟨d,a,b,c,ds,aj,bk,cl,dj,ak,al,dk,dl,bl,_⟩ := Zinc.remaining fr
  have f := Zinc.frame_intro ak al dj bl dk.symm dl.symm
  have r (v : Z) := honest (restrict_double H.double i v) (fr:=f)
  have w (v : Z) := point_cut (restrict_double H.double i v) (f:=f)
  have t := actual L fr aj bk cl ds
  have m := Wren.empty_faces L i
  simp only [sum3,H.points,H.rest] at m
  have h (v : Z) := Wren.empty_even (restrict_double H.double i v)
  have := h 0; have := h 1; have := h 2
  by_cases u : C (restrictList L i 2) 0=2
  · exact go t (r 0 (by omega)) (r 1 (by omega)) (w 2 u)
  by_cases y : C (restrictList L i 0) 0=2
  · exact go t.turn (r 1 (by omega)) (r 2 (by omega)) (w 0 y)
  exact go t.turn.turn (r 2 (by omega)) (r 0 (by omega)) (w 1 (by omega))

def pay0 (p q : Ten) := gate
    ⟨0,0,0,0,p.e,p.f,p.g,p.h,p.i,p.j⟩
    ⟨p.a,p.b,p.c,p.d,q.a,q.b,q.c,q.d,q.e,q.f⟩

def pay1 (p q : Ten) := gate
    ⟨0,0,0,0,p.b,p.c,p.d,p.h,p.i,p.j⟩
    ⟨p.a,p.e,p.f,p.g,q.a,q.b,q.c,q.g,q.h,q.i⟩

def pay2 (p q : Ten) := gate
    ⟨0,0,0,0,p.a,p.c,p.d,p.f,p.g,p.j⟩
    ⟨p.b,p.e,p.h,p.i,q.a,q.d,q.e,q.g,q.h,q.j⟩

def pay3 (p q : Ten) := gate
    ⟨0,0,0,0,p.a,p.b,p.d,p.e,p.g,p.i⟩
    ⟨p.c,p.f,p.h,p.j,q.b,q.d,q.f,q.g,q.i,q.j⟩

def pay4 (p q : Ten) := gate
    ⟨0,0,0,0,p.a,p.b,p.c,p.e,p.f,p.h⟩
    ⟨p.d,p.g,p.i,p.j,q.c,q.e,q.f,q.h,q.i,q.j⟩

def allRows (p q : Ten) :=
  pay4 p q && pay0 p q && pay1 p q && pay2 p q && pay3 p q

theorem all_ok (H : Bare L) (fr : Five s i j k l) :
    allRows (pairs5 L i j k l s) (triples5 L i j k l s)=true := by
  have u := rule H fr
  have v := rule H (second_frame fr)
  have w := rule H (Merlin.third_first fr)
  have y := rule H (Merlin.last_first fr)
  have z := rule H (focus fr)
  obtain ⟨si,sj,sk,sl,_⟩ := fr
  simp only [outside,inside,Merlin.triple,
    Xij_symm L j i,Xij_symm L k i,Xij_symm L l i,
    Xij_symm L k j,Xij_symm L l j,Xij_symm L s i,Xij_symm L s j,Xij_symm L l k,
    Xij_symm L s k,Xij_symm L s l,
    count12 L j i,count12 L k i,count12 L l i,count12 L k j,count23 L _ k j,
    count12 L l j,count23 L _ l j,count12 L s i,count23 L _ s j,
    count12 L l k,count23 L _ l k,count12 L s j,count23 L _ s k,
    count12 L s k,count23 L _ s l,
    H.rest]
      at u v w y z
  simp only [allRows,Bool.and_eq_true]
  exact ⟨⟨⟨⟨z,u⟩,v⟩,w⟩,y⟩

end Ternary.Bittern
