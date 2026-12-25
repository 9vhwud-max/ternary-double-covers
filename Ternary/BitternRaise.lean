import Ternary.AlbatrossFinal

/-! Suspension with labelled pairs and triples preserved on every old axis. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Hazel (rise atop doublet_sum atop_one atop_pair twins rise_X rise_Xij rise_hits rise_zero rise_next)
open Spruce (Ten)
open Ibis hiding degree
open Wagtail hiding ledger room
open Magpie
open Finch
variable {d : Nat} {L : List (Box d)} {A : List (Box (d+1))}
variable {s i j k : Fin d} {o : Fin d → Z}
/-- Preserve the labels of all old pairs and triples. -/
structure Raised (L : List (Box d)) (A : List (Box (d+1))) : Prop where
  hub : ∃ o, Hub A 0 o
  isolated : ∀ i, Xij A 0 i=0
  edges : ∀ i j : Fin d, Xij A i.succ j.succ=Xij L i j
  faces : ∀ {i j k : Fin d}, Distinct i j k →
    count A i.succ j.succ k.succ=count L i j k
  star : ∀ {i j : Fin d}, i≠j → count A 0 i.succ j.succ=Xij L i j

theorem axis_above (e : Side) (x : Box d) (i : Fin d) :
    axis (atop e x) i.succ=axis x i := rfl

variable {x : Box d} {R : List (Box d)}

theorem raise_edge (hx : pairs x=0) (G : ∀ f, total L f=2*f x+total R f)
    (i j : Fin d) : Xij (rise x R) i.succ j.succ=Xij L i j := by
  by_cases ij : i=j
  · subst j; simp [Xij]
  rw [← pair_total _ (fun e => ij (Fin.succ_inj.mp e)),← pair_total _ ij,
    G,rise,total_cons,total_cons,total_cons,doublet_sum]
  simp only [pair,wide,atop_one,atop_pair,axis_above,hx,show (1:Nat)≠2 by decide,
    show (0:Nat)≠2 by decide,false_and,ite_false,Nat.mul_zero,Nat.zero_add]
  apply congrArg (total R); funext y
  have := wide2 y ij
  unfold wide at this
  first | unfold pair | unfold cube
  unfold wide
  grind

theorem raise_face (hx : pairs x=0) (G : ∀ f, total L f=2*f x+total R f)
    (u : Distinct i j k) :
    count (rise x R) i.succ j.succ k.succ=count L i j k := by
  unfold count
  rw [G,rise,total_cons,total_cons,total_cons,doublet_sum]
  simp only [cube,wide,atop_one,atop_pair,axis_above,hx,show (1:Nat)≠3 by decide,
    show (0:Nat)≠3 by decide,false_and,ite_false,Nat.mul_zero,Nat.zero_add]
  apply congrArg (total R); funext y
  have := wide3 y u.1 u.2.1 u.2.2
  unfold wide at this
  first | unfold pair | unfold cube
  unfold wide
  grind

theorem raise_star (hx : pairs x=0) (G : ∀ f, total L f=2*f x+total R f) (ij : i≠j) :
    count (rise x R) 0 i.succ j.succ=Xij L i j := by
  unfold count
  rw [← pair_total _ ij,G,rise,total_cons,total_cons,total_cons,doublet_sum]
  simp [pair,cube,wide,atop_one,atop_pair,Hazel.atop_axis,axis_above,hx,isPair]
  rfl

theorem raise (h : Double L) (a : C L 0=2) (b : C L 1=0) :
    ∃ A, Raised L A := by
  obtain ⟨x,R,hx,_,g⟩ := twins h a b
  have u : C R 0=0 := by
    unfold C at a ⊢; rw [g,hx,ite_eq_left rfl] at a; omega
  have r : C R 1=0 := by
    unfold C at b ⊢; rw [g,hx,ite_eq_right (show (0:Nat)≠1 by decide)] at b; omega
  refine ⟨rise x R,?_,rise_Xij x R hx r,raise_edge hx g,raise_face hx g,raise_star hx g⟩
  have H : Double (rise x R) := by
    intro p
    rw [rise_hits]
    have t := h p.2
    change total L (fun y => hit y p.2) = 2 at t
    rwa [g] at t
  have z := (rise_zero x R).trans u
  have e : C (rise x R) 1=3 := by rw [rise_next x R 0 hx,r,u]; rfl
  obtain ⟨j,j₀,v⟩ := Joint.star H z e
  have jn : j=0 := by
    by_cases p : j=0
    · exact p
    have := v 0 (Ne.symm p)
    have := rise_X x R hx u
    omega
  subst j
  exact getHub H z e j₀ v

end Ternary.Bittern
