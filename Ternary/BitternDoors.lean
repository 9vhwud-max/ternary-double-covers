import Ternary.BitternCuts

/-! Every vertex is incident to a heavy pair. -/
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
open Albatross (open4 doors)
open Wagtail (choose_aim)

theorem finds (H : Raised L A) (i : Fin 5) :
    ∃ j, i≠j ∧ 3≤Xij L i j := by
  obtain ⟨o,h⟩ := H.hub
  obtain ⟨t,f⟩ := choose_aim h i.succ (above _)
  have e : t≠0 := by
    intro a
    have := f.heavy
    rw [a,Xij_symm,H.isolated] at this
    omega
  obtain ⟨j,rfl⟩ := after e
  have := f.heavy
  rw [H.edges] at this
  exact ⟨j,fun u => f.ne (congrArg Fin.succ u),this⟩

theorem door (H : Raised L A) (fr : Five s i j k l) :
    open4 (Xij L i j) (Xij L i k) (Xij L i l) (Xij L i s)=true := by
  obtain ⟨x,u,g⟩ := finds H i
  obtain ⟨_,_,_,_,_,_,_,_,_,_,all⟩ := fr
  apply decide_eq_true
  rcases all x with rfl|rfl|rfl|rfl|rfl <;> grind

theorem doors_ok (H : Raised L A) (fr : Five s i j k l) :
    doors (pairs5 L i j k l s)=true := by
  have a := door H fr
  have b := door H (second_frame fr)
  have c := door H (Merlin.third_first fr)
  have d := door H (Merlin.last_first fr)
  simp only [Xij_symm L j i,Xij_symm L k i,Xij_symm L l i,
    Xij_symm L k j,Xij_symm L l j,Xij_symm L l k] at b c d
  simp only [doors,Bool.and_eq_true]
  exact ⟨⟨⟨a,b⟩,c⟩,d⟩

theorem fifth_ok (H : Raised L A) (fr : Five s i j k l) :
    open4 (pairs5 L i j k l s).d (pairs5 L i j k l s).g
      (pairs5 L i j k l s).i (pairs5 L i j k l s).j=true := by
  have t := door H (focus fr)
  simpa only [pairs5,edgeList,Xij_symm L s i,Xij_symm L s j,Xij_symm L s k,Xij_symm L s l] using t

def noOne (p : Ten) := p.a≠1 ∧ p.b≠1 ∧ p.c≠1 ∧ p.d≠1 ∧ p.e≠1 ∧
  p.f≠1 ∧ p.g≠1 ∧ p.h≠1 ∧ p.i≠1 ∧ p.j≠1

theorem blanks (H : Bare L) (fr : Five s i j k l) : noOne (pairs5 L i j k l s) := by
  have p {i j : Fin 5} (e : i≠j) :=
    Wren.no_lone_pair H.double (Nat.le_of_eq H.points) e (H.rest i) (H.rest j)
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,_⟩ := fr
  exact ⟨p ij,p ik,p il,p si.symm,p jk,p jl,p sj.symm,p kl,p sk.symm,p sl.symm⟩

end Ternary.Bittern
