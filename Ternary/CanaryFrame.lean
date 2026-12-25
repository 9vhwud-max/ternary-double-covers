import Ternary.CanaryCuts

/-! Organize the five cuts by one distinguished axis and four missing triples. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest actual outside inside
  focus second_frame)
open Spruce (Rib)
open Zinc (Five Keeps)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
variable {L : List (Box 5)} {s i j k l : Fin 5}
variable {p q x y z : Seat}
/-- The four triples not seen on the distinguished coordinate;
entry i is the one missing i. -/
structure End4 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def back (L : List (Box 5)) (i j k l : Fin 5) : End4 :=
  ⟨Sora.count L j k l,Sora.count L i k l,Sora.count L i j l,Sora.count L i j k⟩

def mass (r : End4) := r.a+r.b+r.c+r.d

def lines (p q : Seat) := card1 p.x+q.n
def pairs2 (p q : Seat) := card2 p.x+card1 q.x
def triples (q : Seat) (r : End4) := card2 q.x+mass r

def ext0 (p q : Seat) : Seat :=
  ⟨p.n,⟨p.x.b,p.x.c,p.x.d,q.n,p.x.h,p.x.i,q.x.b,p.x.j,q.x.c,q.x.d⟩⟩

def inc0 (p q : Seat) (r : End4) : Seat :=
  ⟨p.x.a,⟨p.x.e,p.x.f,p.x.g,q.x.a,r.d,r.c,q.x.e,r.b,q.x.f,q.x.g⟩⟩

def ext1 (p q : Seat) : Seat :=
  ⟨p.n,⟨p.x.a,p.x.c,p.x.d,q.n,p.x.f,p.x.g,q.x.a,p.x.j,q.x.c,q.x.d⟩⟩

def inc1 (p q : Seat) (r : End4) : Seat :=
  ⟨p.x.b,⟨p.x.e,p.x.h,p.x.i,q.x.b,r.d,r.c,q.x.e,r.a,q.x.h,q.x.i⟩⟩

def ext2 (p q : Seat) : Seat :=
  ⟨p.n,⟨p.x.a,p.x.b,p.x.d,q.n,p.x.e,p.x.g,q.x.a,p.x.i,q.x.b,q.x.d⟩⟩

def inc2 (p q : Seat) (r : End4) : Seat :=
  ⟨p.x.c,⟨p.x.f,p.x.h,p.x.j,q.x.c,r.d,r.b,q.x.f,r.a,q.x.h,q.x.j⟩⟩

def ext3 (p q : Seat) : Seat :=
  ⟨p.n,⟨p.x.a,p.x.b,p.x.c,q.n,p.x.e,p.x.f,q.x.a,p.x.h,q.x.b,q.x.c⟩⟩

def inc3 (p q : Seat) (r : End4) : Seat :=
  ⟨p.x.d,⟨p.x.g,p.x.i,p.x.j,q.x.d,r.c,r.b,q.x.g,r.a,q.x.i,q.x.j⟩⟩

structure Across (p q : Seat) (r : End4) : Prop where
  main : Passage p q
  u : Passage (ext0 p q) (inc0 p q r)
  v : Passage (ext1 p q) (inc1 p q r)
  w : Passage (ext2 p q) (inc2 p q r)
  z : Passage (ext3 p q) (inc3 p q r)

theorem across (h : Double L) (fr : Five s i j k l) :
    Across (old L i j k l) (fresh L s i j k l) (back L i j k l) := by
  have lead {s i j k l} (g : Five s i j k l) :
      Passage (old L j k l s) (fresh L i j k l s) := by
    obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := g
    apply passage h
    refine ⟨ij,ik,il,si.symm,jk,jl,sj.symm,kl,sk.symm,sl.symm,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  have u := lead fr
  have v := lead (second_frame fr)
  have w := lead (Merlin.third_first fr)
  have z := lead (Merlin.last_first fr)
  simp only [old,fresh,outside,inside,Merlin.triple,
    Xij_symm L j i,Xij_symm L k i,Xij_symm L l i,
    Xij_symm L k j,Xij_symm L l j,Xij_symm L l k,
    count12 L j i,count12 L k i,count12 L l i,count12 L k j,count23 L _ k j,
    count12 L l j,count23 L _ l j,count12 L l k,count23 L _ l k] at u v w z
  refine ⟨passage h fr,?_,?_,?_,?_⟩
  all_goals
    simp only [old,fresh,outside,inside,Merlin.triple,
      Xij_symm L s i,Xij_symm L s j,Xij_symm L s k,Xij_symm L s l,
      count12 L s i,count12 L s j,count12 L s k,count23 L _ s j,count23 L _ s k,count23 L _ s l]
    assumption

theorem totals (L : List (Box 5)) (fr : Five s i j k l) :
    lines (old L i j k l) (fresh L s i j k l)=C L 1 ∧
    pairs2 (old L i j k l) (fresh L s i j k l)=C L 2 ∧
    triples (fresh L s i j k l) (back L i j k l)=C L 3 := by
  have v := sum_Xi L; rw [Zinc.five_sum fr] at v
  have w := Finch.mass_pairs L fr
  have z := Finch.mass_triples L fr
  simp only [lines,pairs2,triples,old,fresh,outside,inside,back,Merlin.triple,pairs5,
    triples5,edgeList,faceList,mass,Spruce.mass,card1,card2,
    Xij_symm L s i,Xij_symm L s j,Xij_symm L s k,Xij_symm L s l,
    count12 L s i,count12 L s j,count12 L s k,count23 L _ s j,count23 L _ s k,
    count23 L _ s l] at w z ⊢
  omega

end Ternary.Canary
