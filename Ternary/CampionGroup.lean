import Ternary.CampionColours

/-! Keep one distinguished coordinate in the general shield inequality. -/
namespace Ternary.Campion
open Lower Chart
set_option maxHeartbeats 3390000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
open Redstart
open Stilts
open Wheatears
open Cattleegret
open Crake
variable {Q : List (Box d)} {e : Nat}
open Firefinch
open Greatauk
open Crossbill
variable {o : Nat} {D P : List (Box o)} {g : Fin o → Fin d}
open Tody
variable {J : List (Fin d)}
open Turaco
theorem perm {I J : List (Fin d)} (p : I.Perm J) (A : List (Box d)) (w : Window d) :
    hits A I w=hits A J w := by
  unfold hits
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [total_cons,total_cons,ih]
  | swap _ _ _ => simp only [total_cons];omega
  | trans _ _ a b => exact a.trans b

theorem last (s : J.Nodup) (m : i∈J) :
    ∃ K, (K++[i]).Nodup ∧ J.Perm (K++[i]) ∧ J.length=K.length+1 := by
  have t : ∀ L : List (Fin d), (i::L).Perm (L++[i]) := by
    intro L
    induction L with
    | nil => exact .refl _
    | cons a L ih => exact (List.Perm.swap _ _ _).trans (.cons a ih)
  have z := (List.perm_cons_erase m).trans (t _)
  exact ⟨_,z.nodup s,z,by simpa using z.length_eq⟩

theorem group (r : Critical A M) (s : J.Nodup) (m : i∈J) (q : Shields A M Q J) :
    2^(J.length-1)*(2*2^d+3+unit (Solo A i))+2*Q.length ≤
      2^(J.length-1)*(2*(A.length+(M.length+Q.length)))+mass id Q [(i,none)] := by
  obtain ⟨K,v,t,y⟩ := last s m
  have u : Shields A M Q (K++[i]) := by
    intro w e
    exact q w ⟨e.1,e.2.1,by rw [perm t];exact e.2.2⟩
  have a (x : Cut) := fees r (Q:=Q) [(i,x)] K.reverse
    (by simpa using v) (by simp) (by simpa using u)
  have b := four_mono a
  simp only [List.length_reverse,four_add,four_mul] at b
  have n : Greylag.four (fun u => Crossbill.price A (M++Q) [(i,u)])=
      2*(A.length+(M.length+Q.length)) := by
    have h := Crossbill.split A (M++Q) [] i
    simpa only [Crossbill.price,mass_empty,List.length_append] using h
  rw [n] at b
  rw [y,Nat.add_sub_cancel]
  have := Nat.mul_le_mul_left (2^K.length) (single r i)
  have := payback Q i
  omega

end Ternary.Campion
