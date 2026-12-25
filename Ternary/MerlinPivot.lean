import Ternary.MerlinCases

/-! A price for a single slicing direction, applied to column 3 in form C. -/
namespace Ternary.Merlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Ibis hiding degree
open Wagtail hiding ledger room
open Finch
open Spruce (Ten)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}

open Wren (room)

theorem triple (L : List (Box 5)) (i j k : Fin 5) :
    Spruce.tri L i j k=count L i j k := by
  unfold Spruce.tri count cube
  apply same; intro x _
  rcases wide_bit x i with u|u <;> rcases wide_bit x j with v|v <;>
    rcases wide_bit x k with w|w <;> unfold wide at * <;> simp [u,v,w]

theorem last_first (f : Zinc.Five s i j k l) : Zinc.Five s l i j k := by
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := f
  refine ⟨sl,si,sj,sk,il.symm,jl.symm,kl.symm,ij,ik,jk,?_⟩
  intro t; rcases all t with e|e|e|e|e <;> simp [e]

def weightL (p q : Ten) := p.c+p.f+p.h+p.j+q.b+q.d+q.f+q.g+q.i+q.j

theorem column_price (h : Double L) (fr : Zinc.Five s i j k l) :
    138 ≤ 7*C L 0 + 6*C L 1 + 4*C L 2 + 8*Xi L l +
      8*weightL (pairs5 L i j k l s) (triples5 L i j k l s) := by
  have rot := last_first fr
  obtain ⟨s',i',j',k',hs,hi,hj,hk,g⟩ := Zinc.remaining rot
  have t := (Spruce.cut L rot hi hs hj hk).total
  rw [Spruce.weight _ g,Spruce.weight _ g,Spruce.weight _ g] at t
  have a := Wren.empty_faces L l
  have b := Zinc.width1 L l
  have c := mass_pairs L fr
  have r (v) := Yarrow.first_three (restrict_double h l v)
  have := r 0; have := r 1; have := r 2
  have z : Xij L l l=0 := by simp [Xij]
  simp only [Spruce.wt,Spruce.old,Spruce.arm,triple,sum3,weightL,edgeList,faceList,pairs5,
    triples5,Spruce.mass,Zinc.deg,Zinc.five_sum fr,z,Xij_symm L l i,Xij_symm L l j,
    Xij_symm L l k,Xij_symm L s j,Xij_symm L s k,
    count12 L l i,count12 L l j,count12 L l k,
    count23 L _ l j,count23 L _ l k,count23 L _ s j,count23 L _ s k] at a b c t ⊢
  omega

theorem no_spoke (H : Hub L s o) (fr : Zinc.Five s i j k l) (c : C L 2=10)
    (p : pairs5 L i j k l s=spoke)
    (q : triples5 L i j k l s=cL ∨ triples5 L i j k l s=cR) : False := by
  have u := fr.2.2.2.1
  have h := column_price H.double fr
  rw [H.noPoints,H.lines,c,H.rest l (Ne.symm u),p] at h
  rcases q with e|e <;> rw [e] at h <;> revert h <;> decide

end Ternary.Merlin
