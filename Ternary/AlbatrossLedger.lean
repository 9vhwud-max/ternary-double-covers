import Ternary.AlbatrossCentre

/-! Evaluate the five tests on the same twenty counts. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Sora (Hub)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
open Zinc (Keeps Five)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}
def pay0 (p q : Ten) := gate
    ⟨0,0,0,3,p.e,p.f,p.g,p.h,p.i,p.j⟩
    ⟨p.a,p.b,p.c,p.d,q.a,q.b,q.c,q.d,q.e,q.f⟩

def pay1 (p q : Ten) := gate
    ⟨0,0,0,3,p.b,p.c,p.d,p.h,p.i,p.j⟩
    ⟨p.a,p.e,p.f,p.g,q.a,q.b,q.c,q.g,q.h,q.i⟩

def pay2 (p q : Ten) := gate
    ⟨0,0,0,3,p.a,p.c,p.d,p.f,p.g,p.j⟩
    ⟨p.b,p.e,p.h,p.i,q.a,q.d,q.e,q.g,q.h,q.j⟩

def pay3 (p q : Ten) := gate
    ⟨0,0,0,3,p.a,p.b,p.d,p.e,p.g,p.i⟩
    ⟨p.c,p.f,p.h,p.j,q.b,q.d,q.f,q.g,q.i,q.j⟩

def pay4 (p q : Ten) := central
    ⟨0,0,0,0,p.a,p.b,p.c,p.e,p.f,p.h⟩
    ⟨p.d,p.g,p.i,p.j,q.c,q.e,q.f,q.h,q.i,q.j⟩

def allRows (p q : Ten) :=
  pay4 p q && pay0 p q && pay1 p q && pay2 p q && pay3 p q

theorem second_frame (fr : Five s i j k l) : Five s j i k l := by
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := fr
  refine ⟨sj,si,sk,sl,ij.symm,jk,jl,ik,il,kl,?_⟩
  intro t; rcases all t with g|g|g|g|g <;> simp [g]

theorem all_ok (H : Hub L s o) (fr : Five s i j k l) :
    allRows (pairs5 L i j k l s) (triples5 L i j k l s)=true := by
  have u := face_rule H fr
  have v := face_rule H (second_frame fr)
  have w := face_rule H (Merlin.third_first fr)
  have y := face_rule H (Merlin.last_first fr)
  have z := center_rule H fr
  obtain ⟨si,sj,sk,sl,_⟩ := fr
  simp only [outside,inside,Merlin.triple,
    Xij_symm L j i,Xij_symm L k i,Xij_symm L l i,
    Xij_symm L k j,Xij_symm L l j,Xij_symm L s i,Xij_symm L s j,Xij_symm L l k,
    Xij_symm L s k,Xij_symm L s l,
    count12 L j i,count12 L k i,count12 L l i,count12 L k j,count23 L _ k j,
    count12 L l j,count23 L _ l j,count12 L s i,count23 L _ s j,
    count12 L l k,count23 L _ l k,count12 L s j,count23 L _ s k,
    count12 L s k,count23 L _ s l,
    H.center,H.rest i si.symm,H.rest j sj.symm,H.rest k sk.symm,H.rest l sl.symm]
      at u v w y z
  simp only [allRows,Bool.and_eq_true]
  exact ⟨⟨⟨⟨z,u⟩,v⟩,w⟩,y⟩

end Ternary.Albatross
