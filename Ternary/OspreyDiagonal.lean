import Ternary.OspreyWalk

/-! A bare diagonal demands nine odd directions, but the three columns supply at most eight. -/
namespace Ternary.Osprey
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Ibis hiding degree
open Wagtail hiding ledger room
open Finch
open Merlin
open Spruce (Ten)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}

open Wren (room)

theorem no_bent (H : Hub L s o) (fr : Zinc.Five s i j k l)
    (t : C L 3=8) : pairs5 L i j k l s≠bent := by
  intro e
  have z := (Bool.and_eq_true _ _).mp (readout H fr t _ e bent_ok)
  have bad : identical bent skew=false := by decide
  rw [bad] at z; exact Bool.false_ne_true z.1

theorem no_skew (H : Hub L s o) (fr : Zinc.Five s i j k l)
    (t : C L 3=8) : pairs5 L i j k l s≠skew := by
  intro e
  have z := (Bool.and_eq_true _ _).mp (readout H fr t _ e skew_ok)
  have q := of_decide_eq_true z.2
  simp only [triples5,faceList] at q
  simp only [pairs5,edgeList,skew,Spruce.Ten.mk.injEq] at e
  obtain ⟨pij,pik,pil,pis,pjk,pjl,pjs,pkl,_,pls⟩ := e
  have a : Aim L s i l := by
    rcases Finch.outside H fr with h|h
    · exact h
    · omega
  have ff := fr
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := fr
  have b : Aim L s l j := by
    obtain ⟨x,h⟩ := choose_aim H l sl.symm
    have m := h.heavy
    have n := h.ne
    rcases all x with u|u|u|u|u <;> subst x
    · omega
    · have := a.mutual h H; omega
    · exact h
    · rw [Xij_symm L l k] at m; omega
    · exact (n rfl).elim
  have v := reverse_panel H ⟨il,ij,jl.symm⟩ b sj.symm ((Xij_symm L l j).trans pjl)
  rw [count23 L i l j] at v
  have w := panel_bound H.double ij k
  have y := panel_bound H.double ij s
  have d := panel_bound H.double ij i
  have f := panel_bound H.double ij j
  have m := panel_total H.double ij
  rw [Zinc.five_sum ff,H.noPoints,H.rest i si.symm,H.rest j sj.symm,pij] at m
  simp only [allowance,ik,ij,jk.symm,si.symm,sj,ne_eq,not_true_eq_false,
    not_false_eq_true,true_and,false_and,and_false,ite_true,ite_false,
    H.rest k sk.symm,H.center,Xij_symm L k j,Xij_symm L s j,pjk,pik,pis,pjs,
    count23 L i k j,count23 L i s j] at w y d f
  omega

theorem no_mixed_cycle (H : Hub L s o) (fr : Zinc.Five s i j k l)
    (t : C L 3=8) (ij : Xij L i j=0) (ik : Xij L i k=2)
    (il : Xij L i l=3) (is' : Xij L i s=0)
    (jk : Xij L j k=4 ∧ Xij L j l=3 ∨ Xij L j k=3 ∧ Xij L j l=4)
    (js : Xij L j s=0) (kl : Xij L k l=0)
    (ks : Xij L k s=0) (ls : Xij L l s=0) : False := by
  rcases jk with ⟨u,v⟩|⟨u,v⟩
  · apply no_skew H fr t
    simp only [pairs5,edgeList,skew,ij,ik,il,is',u,v,js,kl,ks,ls]
  · apply no_bent H fr t
    simp only [pairs5,edgeList,bent,ij,ik,il,is',u,v,js,kl,ks,ls]

end Ternary.Osprey
