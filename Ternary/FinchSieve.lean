import Ternary.FinchOrbit

/-! Sift 5005 integer splits around one fixed reciprocal edge in the kernel. -/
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

def sieve : Bool :=
  Wren.upto (fun a =>
  Wren.upto (fun b =>
  Wren.upto (fun c =>
  Wren.upto (fun d =>
  Wren.upto (fun m =>
  Wren.upto (fun f =>
  Wren.upto (fun g =>
  Wren.upto (fun h =>
  Wren.upto (fun i =>
    let p : Ten := ⟨a,b,c,d,4+m,f,g,h,i,6-a-b-c-d-m-f-g-h-i⟩
    !edgeTest p || !solvent p 11 || orbit p) (6-a-b-c-d-m-f-g-h)) (6-a-b-c-d-m-f-g)) (6-a-b-c-d-m-f)) (6-a-b-c-d-m))
      (6-a-b-c-d)) (6-a-b-c)) (6-a-b)) (6-a)) 6

set_option maxHeartbeats 30000000 in
theorem sift : sieve=true := by decide +kernel

theorem extract (p : Ten) (h : Spruce.mass p=10) (r : 4≤p.e)
    (v : edgeTest p=true) (u : solvent p 11=true) : orbit p=true := by
  have t := sift
  unfold sieve at t
  unfold Spruce.mass at h
  have t := Wren.upto_use (v:=p.a) t (by omega)
  have t := Wren.upto_use (v:=p.b) t (by omega)
  have t := Wren.upto_use (v:=p.c) t (by omega)
  have t := Wren.upto_use (v:=p.d) t (by omega)
  have t := Wren.upto_use (v:=p.e-4) t (by omega)
  have t := Wren.upto_use (v:=p.f) t (by omega)
  have t := Wren.upto_use (v:=p.g) t (by omega)
  have t := Wren.upto_use (v:=p.h) t (by omega)
  have t := Wren.upto_use (v:=p.i) t (by omega)
  have e : 6-p.a-p.b-p.c-p.d-(p.e-4)-p.f-p.g-p.h-p.i=p.j := by omega
  simp only [e,Nat.add_sub_of_le r] at t
  change ((!edgeTest p || !solvent p 11) || orbit p)=true at t
  simpa [v,u] using t

theorem normal_form (H : Hub L s o) (c : C L 2=10) (t : C L 3=11) : Normal L s := by
  obtain ⟨j,k,hj,hk,ne,h⟩ := reciprocal H (by omega)
  obtain ⟨i,l,F⟩ := Zinc.complete hj.symm hk.symm ne
  have fr : Zinc.Five s i j k l := by
    obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := F
    refine ⟨sk,si,sj,sl,ik.symm,jk.symm,kl,ij,il,jl,?_⟩
    intro t; rcases all t with e|e|e|e|e <;> simp [e]
  apply normal_use fr
  exact extract _ ((mass_pairs L fr).trans c) h (screen H fr) (t ▸ solvency H fr)

end Ternary.Finch
