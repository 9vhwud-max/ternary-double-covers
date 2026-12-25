import Ternary.CanaryClash

/-! Apply the two obstructions in all surviving frames. -/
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
def view (L : List (Box 5)) (s i j k l : Fin 5) : Leaf :=
  ⟨old L i j k l,fresh L s i j k l,back L i j k l⟩

theorem across_at (h : Double L) (fr : Five s i j k l) {u : Leaf}
    (e : view L s i j k l=u) : Across u.p u.q u.r := by
  subst u
  exact across h fr

theorem ban3 (h : Double L) (fr : Five s i j k l) (e : view L s i j k l=leaf3) :
    False := by
  have f : Five l s j i k := by
    obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := fr
    refine ⟨sl.symm,jl.symm,il.symm,kl.symm,sj,si,sk,ij.symm,jk,ik,?_⟩
    intro a; rcases all a with r|r|r|r|r <;> simp [r]
  simp only [view,leaf3,Leaf.mk.injEq,Seat.mk.injEq,Ten.mk.injEq,End4.mk.injEq,
    old,fresh,back,outside,inside,Merlin.triple] at e
  apply bars h f
  all_goals
    simp only [barsP,barsQ,barsR,barsS,old,fresh,outside,inside,Merlin.triple,Seat.mk.injEq,
      Ten.mk.injEq,Xij_symm L j i,Xij_symm L l i,Xij_symm L l j,Xij_symm L l k,Xij_symm L l s,
      count12 L j i,count12 L l i,count12 L l j,count23 L _ l j,count23 L _ l k,count23 L _ j i,
      count23 L _ l i,count12 L l s]
    omega

theorem ban4 (h : Double L) (fr : Five s i j k l) (e : view L s i j k l=leaf4) :
    False := by
  have f : Five l i s k j := by
    obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := fr
    refine ⟨il.symm,sl.symm,kl.symm,jl.symm,si.symm,ik,ij,sk,sj,jk.symm,?_⟩
    intro a; rcases all a with r|r|r|r|r <;> simp [r]
  simp only [view,leaf4,Leaf.mk.injEq,Seat.mk.injEq,Ten.mk.injEq,End4.mk.injEq,
    old,fresh,back,outside,inside,Merlin.triple] at e
  apply roofs h f
  all_goals
    simp only [roofsP,roofsQ,roofsR,roofsS,old,fresh,outside,inside,Merlin.triple,Seat.mk.injEq,
      Ten.mk.injEq,Xij_symm L l i,Xij_symm L k j,Xij_symm L l j,Xij_symm L l k,Xij_symm L i s,
      Xij_symm L l s,count12 L l i,count23 L _ k j,count12 L l j,count23 L _ l j,count23 L _ l k,
      count12 L i s,count12 L l s,count23 L _ l s]
    omega

theorem ban5 (h : Double L) (fr : Five s i j k l) (e : view L s i j k l=leaf5) :
    False := by
  have f : Five l i s j k := by
    obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := fr
    refine ⟨il.symm,sl.symm,jl.symm,kl.symm,si.symm,ij,ik,sj,sk,jk,?_⟩
    intro a; rcases all a with r|r|r|r|r <;> simp [r]
  simp only [view,leaf5,Leaf.mk.injEq,Seat.mk.injEq,Ten.mk.injEq,End4.mk.injEq,
    old,fresh,back,outside,inside,Merlin.triple] at e
  apply roofs h f
  all_goals
    simp only [roofsP,roofsQ,roofsR,roofsS,old,fresh,outside,inside,Merlin.triple,Seat.mk.injEq,
      Ten.mk.injEq,Xij_symm L l i,Xij_symm L l j,Xij_symm L l k,Xij_symm L i s,Xij_symm L l s,
      count12 L l i,count12 L l j,count23 L _ l j,count23 L _ l k,count12 L i s,count12 L l s,
      count23 L _ l s]
    omega

theorem ban6 (h : Double L) (fr : Five s i j k l) (e : view L s i j k l=leaf6) :
    False := by
  have f : Five k i s l j := by
    obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := fr
    refine ⟨ik.symm,sk.symm,kl,jk.symm,si.symm,il,ij,sl,sj,jl.symm,?_⟩
    intro a; rcases all a with r|r|r|r|r <;> simp [r]
  simp only [view,leaf6,Leaf.mk.injEq,Seat.mk.injEq,Ten.mk.injEq,End4.mk.injEq,
    old,fresh,back,outside,inside,Merlin.triple] at e
  apply roofs h f
  all_goals
    simp only [roofsP,roofsQ,roofsR,roofsS,old,fresh,outside,inside,Merlin.triple,Seat.mk.injEq,
      Ten.mk.injEq,Xij_symm L k i,Xij_symm L k j,Xij_symm L l j,Xij_symm L i s,Xij_symm L k s,
      count12 L k i,count12 L k j,count23 L _ k j,count23 L _ l j,count12 L i s,count12 L k s,
      count23 L _ k s]
    omega

theorem ban7 (h : Double L) (fr : Five s i j k l) (e : view L s i j k l=leaf7) :
    False := by
  have f : Five j i s l k := by
    obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := fr
    refine ⟨ij.symm,sj.symm,jl,jk,si.symm,il,ik,sl,sk,kl.symm,?_⟩
    intro a; rcases all a with r|r|r|r|r <;> simp [r]
  simp only [view,leaf7,Leaf.mk.injEq,Seat.mk.injEq,Ten.mk.injEq,End4.mk.injEq,
    old,fresh,back,outside,inside,Merlin.triple] at e
  apply roofs h f
  all_goals
    simp only [roofsP,roofsQ,roofsR,roofsS,old,fresh,outside,inside,Merlin.triple,Seat.mk.injEq,
      Ten.mk.injEq,Xij_symm L j i,Xij_symm L l k,Xij_symm L i s,Xij_symm L j s,count12 L j i,
      count23 L _ l k,count12 L i s,count12 L j s,count23 L _ j s]
    omega

theorem no_leaves (h : Double L) (fr : Five s i j k l)
    (e : keep (old L i j k l) (fresh L s i j k l) (back L i j k l)=true) :
    False := by
  have u : view L s i j k l∈leaves := kept e
  simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with e|e|e|e|e|e|e|e|e|e|e|e
  · exact ban0 (across_at h fr e)
  · exact ban1 (across_at h fr e)
  · exact ban2 (across_at h fr e)
  · exact ban3 h fr e
  · exact ban4 h fr e
  · exact ban5 h fr e
  · exact ban6 h fr e
  · exact ban7 h fr e
  · exact ban8 (across_at h fr e)
  · exact ban9 (across_at h fr e)
  · exact ban10 (across_at h fr e)
  · exact ban11 (across_at h fr e)

end Ternary.Canary
