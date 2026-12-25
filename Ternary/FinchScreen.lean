import Ternary.FinchFirst

/-! Labelled restrictions once the middle two axes form a heavy pair. -/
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

def edgeTest (p : Ten) : Bool :=
  decide (p.a≠1 ∧ p.b≠1 ∧ p.c≠1 ∧ p.f≠1 ∧ p.h≠1 ∧ p.d+p.g+p.i+p.j≠1 ∧
    (4≤p.c ∨
      ((3≤p.a ∨ 3≤p.b ∨ 3≤p.d) ∧ (3≤p.c ∨ 3≤p.f ∨ 3≤p.h ∨ 3≤p.j)) ∨
      (3≤p.c ∧ (3≤p.f ∨ 3≤p.h ∨ 3≤p.j))))

def solvent (p : Ten) (t : Nat) := decide (360 ≤ 5*direct p+ledger p+12*t)

theorem current (H : Hub L s o) (fr : Zinc.Five s i j k l) :
    72 ≤ direct (pairs5 L i j k l s)+bonus3 (pairs5 L i j k l s) (triples5 L i j k l s) := by
  have := triangle_sum H
  rw [direct_eq L fr,bonus_eq L fr] at this
  omega

theorem solvency (H : Hub L s o) (fr : Zinc.Five s i j k l) :
    solvent (pairs5 L i j k l s) (C L 3)=true := by
  have t := capital_bound H; have := demand_sum s
  rw [direct_eq L fr,ledger_eq L fr] at t
  unfold solvent; apply decide_eq_true
  omega

theorem outside (H : Hub L s o) (fr : Zinc.Five s i j k l) :
    Aim L s i l ∨ (3≤Xij L i j ∨ 3≤Xij L i k ∨ 3≤Xij L i s) := by
  obtain ⟨si,_,_,_,_,_,_,_,_,_,all⟩ := fr
  obtain ⟨x,h⟩ := choose_aim H i (Ne.symm si)
  have := h.ne
  have := h.heavy
  rcases all x with rfl|rfl|rfl|rfl|rfl <;> grind

theorem screen (H : Hub L s o) (fr : Zinc.Five s i j k l) :
    edgeTest (pairs5 L i j k l s)=true := by
  have p := outside H fr
  have z := not_one H
  rw [Zinc.deg,Zinc.five_sum fr,Xij_symm L s i,Xij_symm L s j,Xij_symm L s k,
    Xij_symm L s l,show Xij L s s=0 by simp [Xij],Nat.zero_add] at z
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := fr
  have f : Zinc.Five s l j k i := by
    refine ⟨sl,sj,sk,si,jl.symm,kl.symm,il.symm,jk,ij.symm,ik.symm,?_⟩
    intro t; specialize all t; grind
  have q := outside H f
  rw [Xij_symm L l j,Xij_symm L l k] at q
  have r {a b : Fin 5} (e : a≠b) (u : s≠a) (v : s≠b) : Xij L a b≠1 :=
    Wren.no_lone_pair H.double (Nat.le_trans (Nat.le_of_eq H.noPoints) (by decide)) e
      (H.rest a u.symm) (H.rest b v.symm)
  unfold edgeTest; apply decide_eq_true
  refine ⟨r ij si sj,r ik si sk,r il si sl,r jl sj sl,r kl sk sl,z,?_⟩
  simp only [pairs5,edgeList]
  rcases p with a|a <;> rcases q with b|b
  · exact .inl (a.mutual b H)
  · exact .inr (.inr ⟨a.heavy,b⟩)
  · have t := b.heavy; rw [Xij_symm L l i] at t
    exact .inr (.inl ⟨a,.inl t⟩)
  · exact .inr (.inl ⟨a,.inr b⟩)

end Ternary.Finch
