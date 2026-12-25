import Ternary.AlbatrossPeek

/-! The same arrays in three choices of cutting coordinate. -/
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
def p0 (p : Ten) : Ten :=
    ⟨0,0,0,3,p.e,p.f,p.g,p.h,p.i,p.j⟩
def q0 (p q : Ten) : Ten :=
    ⟨p.a,p.b,p.c,p.d,q.a,q.b,q.c,q.d,q.e,q.f⟩

def p2 (p : Ten) : Ten :=
    ⟨0,0,0,3,p.a,p.c,p.d,p.f,p.g,p.j⟩
def q2 (p q : Ten) : Ten :=
    ⟨p.b,p.e,p.h,p.i,q.a,q.d,q.e,q.g,q.h,q.j⟩

def p4 (p : Ten) : Ten :=
    ⟨0,0,0,0,p.a,p.b,p.c,p.e,p.f,p.h⟩
def q4 (p q : Ten) : Ten :=
    ⟨p.d,p.g,p.i,p.j,q.c,q.e,q.f,q.h,q.i,q.j⟩

def Read (L : List (Box 5)) (i j k l s : Fin 5) (p q : Ten) :=
  outside L j k l s=p ∧ inside L i j k l s=q

variable {p q : Ten}

theorem read0 (H : Hub L s o) (fr : Five s i j k l)
    (hp : pairs5 L i j k l s=p) (hq : triples5 L i j k l s=q) :
    Read L i j k l s (p0 p) (q0 p q) := by
  obtain ⟨si,sj,sk,sl,_⟩ := fr
  subst p q
  simp only [Read,p0,q0,pairs5,triples5,edgeList,faceList,
    outside,inside,Merlin.triple,
    H.center,H.rest j sj.symm,H.rest k sk.symm,H.rest l sl.symm,
    and_self]

theorem read2 (H : Hub L s o) (fr : Five s i j k l)
    (hp : pairs5 L i j k l s=p) (hq : triples5 L i j k l s=q) :
    Read L k i j l s (p2 p) (q2 p q) := by
  obtain ⟨si,sj,sk,sl,_⟩ := fr
  subst p q
  simp only [Read,p2,q2,pairs5,triples5,edgeList,faceList,
    outside,inside,Merlin.triple,Xij_symm L k i,Xij_symm L k j,
    count12 L k i,count12 L k j,count23 L i k j,
    H.center,H.rest i si.symm,H.rest j sj.symm,H.rest l sl.symm,
    and_self]

theorem read4 (H : Hub L s o) (fr : Five s i j k l)
    (hp : pairs5 L i j k l s=p) (hq : triples5 L i j k l s=q) :
    Read L s i j k l (p4 p) (q4 p q) := by
  obtain ⟨si,sj,sk,sl,_⟩ := fr
  subst p q
  simp only [Read,p4,q4,pairs5,triples5,edgeList,faceList,
    outside,inside,Merlin.triple,Xij_symm L s i,Xij_symm L s j,Xij_symm L s k,Xij_symm L s l,
    count12 L s i,count12 L s j,count12 L s k,count23 L i s j,count23 L i s k,
    count23 L i s l,count23 L j s k,count23 L j s l,count23 L k s l,
    H.rest i si.symm,H.rest j sj.symm,H.rest k sk.symm,H.rest l sl.symm,
    and_self]

end Ternary.Albatross
