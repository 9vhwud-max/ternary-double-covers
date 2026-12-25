import Ternary.AlbatrossLedger

/-! Four choices must fit the edge capacities, including at the centre. -/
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
open Wagtail

def open4 (a b c d : Nat) := decide (3≤a ∨ 3≤b ∨ 3≤c ∨ 3≤d)

def ends (x : Nat) := if 4≤x then 2 else if 3≤x then 1 else 0
def spokeEnd (x : Nat) := if 3≤x then 1 else 0

def doors (p : Ten) :=
  open4 p.a p.b p.c p.d && open4 p.a p.e p.f p.g &&
  open4 p.b p.e p.h p.i && open4 p.c p.f p.h p.j

def votesOK (p : Ten) := decide (4 ≤ ends p.a+ends p.b+ends p.c+spokeEnd p.d+
  ends p.e+ends p.f+spokeEnd p.g+ends p.h+spokeEnd p.i+spokeEnd p.j)

theorem door (H : Hub L s o) (fr : Five s i j k l) :
    open4 (Xij L i j) (Xij L i k) (Xij L i l) (Xij L i s)=true := by
  obtain ⟨x,h⟩ := choose_aim H i fr.1.symm
  have := h.ne
  have := h.heavy
  obtain ⟨_,_,_,_,_,_,_,_,_,_,all⟩ := fr
  apply decide_eq_true
  rcases all x with rfl|rfl|rfl|rfl|rfl <;> grind

theorem doors_ok (H : Hub L s o) (fr : Five s i j k l) :
    doors (pairs5 L i j k l s)=true := by
  have a := door H fr
  have b := door H (second_frame fr)
  have c := door H (Merlin.third_first fr)
  have d := door H (Merlin.last_first fr)
  simp only [Xij_symm L j i,Xij_symm L k i,Xij_symm L l i,
    Xij_symm L k j,Xij_symm L l j,Xij_symm L l k] at b c d
  simp only [doors,Bool.and_eq_true]
  exact ⟨⟨⟨a,b⟩,c⟩,d⟩

theorem votes_ok (H : Hub L s o) (fr : Five s i j k l) :
    votesOK (pairs5 L i j k l s)=true := by
  obtain ⟨f,h⟩ := routing H
  have g (i : Fin 5) : votes s f i i=0 := by simp [votes,h.diag]
  have z := Finch.double_sum fr _ (vote_rev s f) g
  rw [vote_total] at z
  have u (x y : Fin 5) : votes s f x y ≤ ends (Xij L x y) := by
    have := vote_price H h x y
    unfold ends; split
    · omega
    · split <;> omega
  have v (x : Fin 5) : votes s f x s ≤ spokeEnd (Xij L x s) := by
    have t := vote_price H h x s
    have : votes s f x s≤1 := by
      rw [votes,show pick s f s x=0 by simp [pick],Nat.add_zero]; exact pick_one _ _ _ _
    unfold spokeEnd; split <;> omega
  apply decide_eq_true
  simp only [pairs5,edgeList,Spruce.mass] at z ⊢
  have := u i j; have := u i k; have := u i l; have := v i; have := u j k; have := u j l; have := v j; have := u k l; have := v k; have := v l
  omega

end Ternary.Albatross
