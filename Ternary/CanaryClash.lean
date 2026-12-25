import Ternary.CanaryCross

/-! Two joint patterns that fail on the common subcuts. -/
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
set_option maxHeartbeats 95000000

def barsP : Seat := ⟨0,⟨2,0,0,0,0,0,0,0,4,3⟩⟩
def barsQ : Seat := ⟨3,⟨0,0,0,0,0,0,4,4,0,0⟩⟩
def barsR : Seat := ⟨0,⟨3,0,0,0,0,0,0,0,4,3⟩⟩
def barsS : Seat := ⟨2,⟨0,0,0,0,0,0,4,4,0,0⟩⟩

theorem bars_left : look barsP barsQ (One bar)=true := by decide +kernel
theorem bars_right : look barsR barsS (One wall)=true := by decide +kernel

theorem bars (h : Double L) (fr : Five s i j k l)
    (a : old L i j k l=barsP)
    (b : fresh L s i j k l=barsQ)
    (c : old L s j k l=barsR)
    (d : fresh L i s j k l=barsS) : False := by
  have f : Five i s j k l := by
    obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := fr
    refine ⟨si.symm,ij,ik,il,sj,sk,sl,jk,jl,kl,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  have u := find h fr a b (by decide +kernel) bars_left
  have v := find h f c d (by decide +kernel) bars_right
  exact matching_conflict h u.one v.one

def roofsP : Seat := ⟨2,⟨0,2,0,0,0,4,0,0,0,2⟩⟩
def roofsQ : Seat := ⟨0,⟨2,0,0,4,3,0,0,0,0,0⟩⟩
def roofsR : Seat := ⟨2,⟨0,2,0,0,0,0,4,0,0,2⟩⟩
def roofsS : Seat := ⟨0,⟨2,0,4,0,3,0,0,0,0,0⟩⟩

theorem roofs_left : look roofsP roofsQ (Two rowCap)=true := by decide +kernel
theorem roofs_right : look roofsR roofsS (One colCap)=true := by decide +kernel

theorem roofs (h : Double L) (fr : Five s i j k l)
    (a : old L i j k l=roofsP)
    (b : fresh L s i j k l=roofsQ)
    (c : old L s j k l=roofsR)
    (d : fresh L i s j k l=roofsS) : False := by
  have f : Five i s j k l := by
    obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := fr
    refine ⟨si.symm,ij,ik,il,sj,sk,sl,jk,jl,kl,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  have u := find h fr a b (by decide +kernel) roofs_left
  have v := find h f c d (by decide +kernel) roofs_right
  exact two_rows h u v.one

end Ternary.Canary
