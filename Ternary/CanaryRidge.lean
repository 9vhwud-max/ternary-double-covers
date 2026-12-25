import Ternary.CanaryWave

/-! The leading line multiplicities are 3 and 2, or 5 and 0. -/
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
set_option Elab.async false

def Ridge (p q : Seat) :=
  (q.n=3 ∨ q.n=5) ∧ p.n=0 ∧ p.x.a=0 ∧ p.x.b=0 ∧ p.x.c=0 ∧ p.x.d+q.n=5

theorem sorted_lines {a b c d m : Nat}
    (n : a+b+c+d+m=5) (h1 : a≠1) (h2 : b≠1) (h3 : c≠1)
    (h4 : d≠1) (h5 : m≠1)
    (u : 6*m+a≤6*m+d) (v : 6*m+b≤6*m+d)
    (w : 6*m+c≤6*m+d) (t : 6*d+m≤6*m+d) :
    (m=3 ∨ m=5) ∧ a=0 ∧ b=0 ∧ c=0 ∧ d+m=5 := by
  have l : a≤d ∧ b≤d ∧ c≤d ∧ d≤m := by omega
  have y : d=0 ∨ d=2 := by omega
  rcases y with y|y <;> omega

theorem ridge (h : Thin L) (v : Level L)
    (u : Wave L s i j k l x y z) (b : Summit L s l x y) :
    Ridge (old L i j k l) (fresh L s i j k l) := by
  have lead {s' i' j' k' l'} (f : Five s' i' j' k' l') :
      6*Xi L s'+Xi L l'≤6*Xi L s+Xi L l := by
    obtain ⟨a,c,d,g⟩ := build_wave h v f
    have r := b g
    unfold waveKey at r
    have := duo_bound x y; omega
  have ⟨e,_,_⟩ := level_all h v u.fr
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := u.fr
  have f0 : Five s j k l i := by
    refine ⟨sj,sk,sl,si,jk,jl,ij.symm,kl,ik.symm,il.symm,?_⟩
    intro t; rcases all t with d|d|d|d|d <;> simp [d]
  have f1 : Five s i k l j := by
    refine ⟨si,sk,sl,sj,ik,il,ij,kl,jk.symm,jl.symm,?_⟩
    intro t; rcases all t with d|d|d|d|d <;> simp [d]
  have f2 : Five s i j l k := by
    refine ⟨si,sj,sl,sk,ij,il,ik,jl,jk,kl.symm,?_⟩
    intro t; rcases all t with d|d|d|d|d <;> simp [d]
  have f3 : Five l i j k s := by
    refine ⟨il.symm,jl.symm,kl.symm,sl.symm,ij,ik,si.symm,jk,sj.symm,sk.symm,?_⟩
    intro t; rcases all t with d|d|d|d|d <;> simp [d]
  have m := Xi_no_one h.double e
  obtain ⟨a,b,c,d,w⟩ := sorted_lines (line_sum h v u.fr) (m i) (m j) (m k) (m l)
    (m s) (lead f0) (lead f1) (lead f2) (lead f3)
  exact ⟨a,e,b,c,d,w⟩

def leading (n : Nat) (x y : Seat) := decide
  (x.n≤n ∧ y.n≤n ∧ n≤x.n+y.n ∧ x.n+y.n≤2*n ∧
   duo y x≤duo x y ∧
   duo (flip0 x) (flip0 y)≤duo x y ∧
   duo (flip1 x) (flip1 y)≤duo x y ∧
   (n=5 → duo (flip2 x) (flip2 y)≤duo x y))

theorem top_two (h : Thin L) (v : Level L)
    (u : Wave L s i j k l x y z) (b : Summit L s l x y) :
    leading (Xi L s) x y=true := by
  have w := u.hit.points
  have lead {a c d : Fin 5} {e f t : Seat} (p : Wave L s a c d l e f t) :
      duo e f≤duo x y := Nat.le_of_add_le_add_left (b p)
  have g := ridge h v u b
  simp only [Rib,Ridge,old,fresh,outside] at w g
  unfold leading
  apply decide_eq_true
  refine ⟨by omega,by omega,by omega,by omega,lead u.switch,lead u.move0,lead u.move1,?_⟩
  intro m
  have k0 : Xi L k=Xi L l := by omega
  have r := b u.move2
  unfold waveKey at r
  rw [k0] at r
  exact Nat.le_of_add_le_add_left r

end Ternary.Canary
