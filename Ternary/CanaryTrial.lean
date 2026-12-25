import Ternary.CanaryKeys

/-! Permute all three columns of a tight section together. -/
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
structure Trial (L : List (Box 5)) (s i j k l : Fin 5) (x y z : Seat) : Prop where
  fr : Five s i j k l
  hit : Meet (old L i j k l) (fresh L s i j k l) x y z
  first : x∈bank
  second : y∈bank
  third : z∈bank

theorem Trial.turn (h : Trial L s i j k l x y z) : Trial L s i j k l y z x :=
  ⟨h.fr,h.hit.turn,h.second,h.third,h.first⟩

theorem Trial.price (h : Trial L s i j k l x y z) : amount L s i j k l=138 := by
  have good : (bank.all fun u => decide (bill u=46))=true := by decide +kernel
  have v {t : Seat} (a : t∈bank) : bill t=46 :=
    of_decide_eq_true (List.all_eq_true.mp good t a)
  rw [amount,paid,← h.hit.total,v h.first,v h.second,v h.third]

theorem Meet.move0 (H : Meet p q x y z) :
    Meet (flip0 p) (flip0 q) (flip0 x) (flip0 y) (flip0 z) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := H.inside
  exact ⟨H.points,b,a,c,d,e,h,i,f,g,j⟩

theorem Trial.move0 (h : Trial L s i j k l x y z) :
    Trial L s j i k l (flip0 x) (flip0 y) (flip0 z) := by
  refine ⟨?_,?_,preserve stable0 h.first,preserve stable0 h.second,preserve stable0 h.third⟩
  · obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := h.fr
    refine ⟨sj,si,sk,sl,ij.symm,jk,jl,ik,il,kl,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  · simpa only [flip0,old,fresh,outside,inside,Merlin.triple,Xij_symm L j i,
      count23 L _ j i] using h.hit.move0

theorem Meet.move1 (H : Meet p q x y z) :
    Meet (flip1 p) (flip1 q) (flip1 x) (flip1 y) (flip1 z) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := H.inside
  exact ⟨H.points,a,c,b,d,f,e,g,h,j,i⟩

theorem Trial.move1 (h : Trial L s i j k l x y z) :
    Trial L s i k j l (flip1 x) (flip1 y) (flip1 z) := by
  refine ⟨?_,?_,preserve stable1 h.first,preserve stable1 h.second,preserve stable1 h.third⟩
  · obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := h.fr
    refine ⟨si,sk,sj,sl,ik,ij,il,jk.symm,kl,jl,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  · simpa only [flip1,old,fresh,outside,inside,Merlin.triple,Xij_symm L k j,
      count23 L _ k j] using h.hit.move1

theorem Meet.move2 (H : Meet p q x y z) :
    Meet (flip2 p) (flip2 q) (flip2 x) (flip2 y) (flip2 z) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := H.inside
  exact ⟨H.points,a,b,d,c,e,g,f,i,h,j⟩

theorem Trial.move2 (h : Trial L s i j k l x y z) :
    Trial L s i j l k (flip2 x) (flip2 y) (flip2 z) := by
  refine ⟨?_,?_,preserve stable2 h.first,preserve stable2 h.second,preserve stable2 h.third⟩
  · obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := h.fr
    refine ⟨si,sj,sl,sk,ij,il,ik,jl,jk,kl.symm,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  · simpa only [flip2,old,fresh,outside,inside,Merlin.triple,Xij_symm L l k,
      count23 L _ l k] using h.hit.move2

end Ternary.Canary
