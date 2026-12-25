import Ternary.SandpiperSlots

/-! Low ranks on one point-free four-dimensional section. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
def card1 (x : Ten) := x.a+x.b+x.c+x.d
def card2 (x : Ten) := x.e+x.f+x.g+x.h+x.i+x.j

def price (x : Ten) := 6*card1 x+4*card2 x

def label (A : List (Box 4)) (i j k l : Fin 4) : Ten :=
  ⟨Xi A i, Xi A j, Xi A k, Xi A l,
    Xij A i j, Xij A i k, Xij A i l, Xij A j k, Xij A j l, Xij A k l⟩

def fits (x : Ten) :=
  Zinc.filter 0 x.a x.b x.c x.d x.e x.f x.g x.h x.i x.j

def extra (x : Ten) := decide (
  x.a≠1 ∧ x.b≠1 ∧ x.c≠1 ∧ x.d≠1 ∧
  (card1 x=3 → card2 x=7 →
    ((x.a=3 → 4≤x.h ∨ 4≤x.i ∨ 4≤x.j) ∧
     (x.b=3 → 4≤x.f ∨ 4≤x.g ∨ 4≤x.j) ∧
     (x.c=3 → 4≤x.e ∨ 4≤x.g ∨ 4≤x.i) ∧
     (x.d=3 → 4≤x.e ∨ 4≤x.f ∨ 4≤x.h))))

variable {A : List (Box 4)} {i j k l : Fin 4}

theorem labelled (A : List (Box 4)) (fr : Joint.Frame i j k l) :
    card1 (label A i j k l)=C A 1 ∧ card2 (label A i j k l)=C A 2 := by
  have b := sum_Xi A; rw [four_sum fr] at b
  exact ⟨b,Spruce.weight A fr⟩

theorem fit (h : Double A) (a : C A 0=0) (fr : Joint.Frame i j k l) :
    fits (label A i j k l)=true := by
  have v := Zinc.allowed h (by omega) fr
  rw [a] at v; exact v

theorem force (h : Double A) (a : C A 0=0) (fr : Joint.Frame i j k l) :
    extra (label A i j k l)=true := by
  have v := labelled A fr
  unfold extra; apply decide_eq_true
  refine ⟨Xi_no_one h a i,Xi_no_one h a j,Xi_no_one h a k,Xi_no_one h a l,?_⟩
  intro b c
  have hc := v.2.symm.trans c
  change Xi A i+Xi A j+Xi A k+Xi A l=3 at b
  change (Xi A i=3 → _) ∧ (Xi A j=3 → _) ∧ (Xi A k=3 → _) ∧ (Xi A l=3 → _)
  have ⟨ij,ik,il,jk,jl,kl,_⟩ := fr
  refine ⟨?_,?_,?_,?_⟩
  · intro u; exact Spruce.heavy_pair h fr a u (by omega) (by omega) (by omega) hc
  · intro u; exact Spruce.heavy_pair h (Zinc.frame_intro ij.symm jk jl ik il kl)
      a u (by omega) (by omega) (by omega) hc
  · intro u; exact Spruce.heavy_pair h (Zinc.frame_intro ik.symm jk.symm kl ij il jl)
      a u (by omega) (by omega) (by omega) hc
  · intro u; exact Spruce.heavy_pair h (Zinc.frame_intro il.symm jl.symm kl.symm ij ik jk)
      a u (by omega) (by omega) (by omega) hc

theorem low (h : Double A) (a : C A 0=0) (fr : Joint.Frame i j k l) :
    price (label A i j k l)=46 ∨ 54≤price (label A i j k l) := by
  have v := labelled A fr
  unfold price; rw [v.1,v.2]
  have r := Chart.volume h
  rw [Yarrow.sum4] at r
  change 1*C A 0+2*C A 1+4*C A 2+8*C A 3+16*C A 4=162 at r
  have := Yarrow.first_three h
  omega

end Ternary.Albatross
