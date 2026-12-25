import Ternary.MagpieDemand

/-! Ordered deductions with a credit only for the pair (1,2). -/
namespace Ternary.Magpie
open Lower Chart
set_option maxHeartbeats 930000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

def unit (p : Nat) := if p=1 then 1 else 0
def two (p : Nat) := if p=2 then 1 else 0
def tri (p : Nat) := if p=3 then 1 else 0
def four (p : Nat) := if 4≤p ∧ p≠5 then 1 else 0
def five (p : Nat) := if p=5 then 1 else 0
def high (p : Nat) := if 4≤p then 1 else 0
def large (p : Nat) := if 5≤p then 1 else 0
def heavy (p : Nat) := if 3≤p then 1 else 0
def present (p : Nat) := if 0<p then 1 else 0
def pot (p : Nat) := if p=2 then 1 else rate p

def charge (p r : Nat) :=
  two p*heavy r + 2*unit p*four r + 2*tri p*high r + 2*four p*high r

def offset (p r : Nat) := unit p * two r

def cap (p : Nat) : Fin 6 := ⟨if p=5 then 5 else min 4 p,by split <;> omega⟩

theorem clipped (p : Nat) :
    pot (cap p)≤pot p ∧
    p+3*(pot (cap p)/2)≤(cap p).val+3*(pot p/2) ∧
    pot (cap p)%2=pot p%2 := by
  by_cases e : p=2
  · subst p; decide
  by_cases g : p=5
  · subst p; decide
  have h : pot (cap p)=2*(min 4 p/2) := by
    unfold pot; rw [ite_eq_right (show (cap p).val≠2 by simp only [cap,g,↓reduceIte]; omega)]
    simp only [cap,g,↓reduceIte,rate]
  rw [h,pot,ite_eq_right e,rate]
  simp only [cap,g,↓reduceIte]; omega

theorem clip_stats (n : Nat) :
    two (cap n)=two n ∧ unit (cap n)=unit n ∧ tri (cap n)=tri n ∧
    heavy (cap n)=heavy n ∧ four (cap n)=four n ∧ high (cap n)=high n := by
  by_cases a : n≤5
  · have eq : (cap n).val=n := by simp only [cap]; split <;> omega
    rw [eq]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have eq : (cap n).val=4 := by simp only [cap]; split <;> omega
  rw [eq]
  simp [unit,tri,heavy,four,high,two,show n≠1 by omega,show n≠2 by omega,
    show n≠3 by omega,show n≠5 by omega,show 4≤n by omega,show 3≤n by omega]

theorem clip_charge (p r : Nat) : charge (cap p) (cap r)=charge p r := by
  obtain ⟨a,b,c,_,e,_⟩ := clip_stats p
  obtain ⟨_,_,_,j',k',l'⟩ := clip_stats r
  simp only [charge,a,b,c,e,j',k',l']

theorem clip_offset (p r : Nat) : offset (cap p) (cap r)=offset p r := by
  simp only [offset,(clip_stats p).2.1,(clip_stats r).1]

theorem charge_zero (p : Nat) : charge p 0=0 ∧ charge 0 p=0 ∧ offset p 0=0 ∧ offset 0 p=0 := by
  simp [charge,two,heavy,unit,tri,high,four,offset]

theorem diagonal (p : Nat) : charge p p=2*four p ∧ offset p p=0 := by
  have z : ∀ x : Fin 6, charge x x=2*four x ∧ offset x x=0 := by decide
  have h := z (cap p)
  rw [clip_charge,clip_offset] at h
  rwa [(clip_stats p).2.2.2.2.1] at h

end Ternary.Magpie
