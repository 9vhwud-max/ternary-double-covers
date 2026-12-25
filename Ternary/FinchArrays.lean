import Ternary.FinchStock

/-! The two ten-entry arrays in lexicographic label order. -/
namespace Ternary.Finch
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Ibis hiding degree
open Wagtail Magpie
open Spruce (Ten)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}

def edgeList (F : Fin 5 → Fin 5 → Nat) (i j k l s : Fin 5) : Ten :=
  ⟨F i j, F i k,
    F i l, F i s,
    F j k, F j l,
    F j s, F k l,
    F k s, F l s⟩

def faceList (F : Fin 5 → Fin 5 → Fin 5 → Nat) (i j k l s : Fin 5) : Ten :=
  ⟨F i j k, F i j l,
    F i j s, F i k l,
    F i k s, F i l s,
    F j k l, F j k s,
    F j l s, F k l s⟩

def restrict3 (F : Fin 5 → Fin 5 → Fin 5 → Nat) (i j k : Fin 5) :=
  if i≠j ∧ i≠k ∧ j≠k then F i j k else 0

theorem double_sum (fr : Zinc.Five s i j k l) (F : Fin 5 → Fin 5 → Nat)
    (h : ∀ i j, F i j=F j i) (z : ∀ i, F i i=0) :
    plane F = 2*Spruce.mass (edgeList F i j k l s) := by
  simp only [plane,Zinc.five_sum fr,edgeList,Spruce.mass,z,h j i,h k i,h l i,h s i,h k j,h l j,h s j,h l k,h s k,h s l]
  omega

set_option maxHeartbeats 2900000 in
theorem triple_sum (fr : Zinc.Five s i j k l) (F : Fin 5 → Fin 5 → Fin 5 → Nat)
    (a : ∀ i j k, F i j k=F j i k) (b : ∀ i j k, F i j k=F i k j) :
    sumT (restrict3 F) = 6*Spruce.mass (faceList F i j k l s) := by
  simp only [sumT,Zinc.five_sum fr]
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,_⟩ := fr
  simp only [faceList,Spruce.mass,restrict3,ij,(Ne.symm ij),ik,(Ne.symm ik),il,(Ne.symm il),si,(Ne.symm si),jk,(Ne.symm jk),jl,(Ne.symm jl),sj,(Ne.symm sj),kl,(Ne.symm kl),sk,(Ne.symm sk),sl,(Ne.symm sl),
    ne_eq,not_true_eq_false,not_false_eq_true,true_and,false_and,and_false,ite_false,ite_true,
    a j i,b _ j i,
    a k i,b _ k i,
    a l i,b _ l i,
    a s i,b _ s i,
    a k j,b _ k j,
    a l j,b _ l j,
    a s j,b _ s j,
    a l k,b _ l k,
    a s k,b _ s k,
    a s l,b _ s l]
  omega

def pairs5 (L : List (Box 5)) := edgeList (Xij L)
def triples5 (L : List (Box 5)) := faceList (count L)

theorem mass_pairs (L : List (Box 5)) (fr : Zinc.Five s i j k l) :
    Spruce.mass (pairs5 L i j k l s) = C L 2 := by
  have z (x) : Xij L x x=0 := by simp [Xij]
  have t := double_sum fr _ (Xij_symm L) z
  unfold plane at t
  rw [sum_Xij] at t
  unfold pairs5; omega

theorem count12 (L : List (Box 5)) (i j k : Fin 5) :
    count L i j k=count L j i k := by unfold count; rw [cube12 i j]

theorem count23 (L : List (Box 5)) (i j k : Fin 5) :
    count L i j k=count L i k j := by unfold count; rw [cube23 i j]

theorem mass_triples (L : List (Box 5)) (fr : Zinc.Five s i j k l) :
    Spruce.mass (triples5 L i j k l s) = C L 3 := by
  have t := triple_sum fr _ (count12 L) (count23 L)
  change sumT (size3 L) = 6*Spruce.mass (triples5 L i j k l s) at t
  rw [size_total] at t
  omega

end Ternary.Finch
