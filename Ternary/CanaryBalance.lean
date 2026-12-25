import Ternary.CanaryFrame

/-! At least one perfect axis unless every cut has price 146 and the cover has five lines. -/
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
def G (p q : Seat) (r : End4) :=
  15*p.n+14*lines p q+12*pairs2 p q+8*triples q r

def receipts (p q : Seat) (r : End4) :=
  paid p q+
  paid (ext0 p q) (inc0 p q r)+
  paid (ext1 p q) (inc1 p q r)+
  paid (ext2 p q) (inc2 p q r)+
  paid (ext3 p q) (inc3 p q r)

variable {r : End4}

theorem balance (p q : Seat) (r : End4) :
    receipts p q r+10*p.n+4*lines p q=3*G p q r := by
  simp only [receipts,paid,bill,price,card1,card2,G,lines,pairs2,triples,mass,
    ext0,ext1,ext2,ext3,inc0,inc1,inc2,inc3]
  omega

theorem Across.cap (h : Across p q r) (n : G p q r=250) :
    10*p.n+4*lines p q≤60 := by
  obtain ⟨a,b⟩ := h.main.low
  obtain ⟨_,_⟩ := h.u.low
  obtain ⟨_,_⟩ := h.v.low
  obtain ⟨_,_⟩ := h.w.low
  obtain ⟨_,_⟩ := h.z.low
  have y := balance p q r
  unfold receipts at y; omega

structure Thin (L : List (Box 5)) : Prop where
  double : Double L
  cost : 15*C L 0+14*C L 1+12*C L 2+8*C L 3=250

def amount (L : List (Box 5)) (s i j k l : Fin 5) :=
  paid (old L i j k l) (fresh L s i j k l)

theorem Thin.total (h : Thin L) (fr : Five s i j k l) :
    G (old L i j k l) (fresh L s i j k l) (back L i j k l)=250 := by
  obtain ⟨a,b,c⟩ := totals L fr
  rw [G,a,b,c]
  exact h.cost

theorem Thin.limit (h : Thin L) : 10≤3*C L 0+2*C L 1 ∧ 10*C L 0+4*C L 1≤60 := by
  obtain ⟨i,j,k,l,f,_⟩ := Albatross.sort L 0
  have v := (across h.double f).cap (h.total f)
  rw [(totals L f).1] at v
  have := h.cost
  have := Bittern.five h.double
  exact ⟨by omega,v⟩

def Level (L : List (Box 5)) : Prop :=
  ∀ {s i j k l}, Five s i j k l → amount L s i j k l≠138

theorem level_all (h : Thin L) (v : Level L) (fr : Five s i j k l) :
    C L 0=0 ∧ C L 1=5 ∧ amount L s i j k l=146 := by
  have lower {s i j k l} (f : Five s i j k l) : 146≤amount L s i j k l := by
    obtain ⟨u,t⟩ := (passage h.double f).low
    have := v f
    unfold amount at this ⊢; omega
  have lead {s i j k l} (g : Five s i j k l) : 146≤amount L i j k l s := by
    obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := g
    apply lower
    refine ⟨ij,ik,il,si.symm,jk,jl,sj.symm,kl,sk.symm,sl.symm,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  have u := lead fr
  have w := lead (second_frame fr)
  have x := lead (Merlin.third_first fr)
  have y := lead (Merlin.last_first fr)
  have e := lower fr
  have r := balance (old L i j k l) (fresh L s i j k l) (back L i j k l)
  rw [h.total fr,(totals L fr).1] at r
  have g := h.limit.1
  simp only [amount,receipts,inc0,inc1,inc2,inc3,ext0,ext1,ext2,ext3,
    back,old,fresh,outside,inside,Merlin.triple,
    Xij_symm L j i,Xij_symm L k i,Xij_symm L l i,
    Xij_symm L k j,Xij_symm L l j,Xij_symm L l k,Xij_symm L s i,
    Xij_symm L s j,Xij_symm L s k,Xij_symm L s l,
    count12 L j i,count12 L k i,count12 L l i,count12 L k j,count23 L _ k j,
    count12 L l j,count23 L _ l j,count12 L l k,count23 L _ l k,
    count12 L s i,count12 L s j,count12 L s k,count23 L _ s j,count23 L _ s k,
    count23 L _ s l] at r u w x y e ⊢
  omega

end Ternary.Canary
