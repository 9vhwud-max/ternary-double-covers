import Ternary.MerlinLocal

/-! The two noncentral letters exhaust the middle edge of the path. -/
namespace Ternary.Merlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Ibis hiding degree
open Wagtail hiding ledger room
open Finch
open Spruce (Ten)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}

open Wren (room)

theorem three_letters (a b x y z : Z → Nat) (r : Z)
    (R : ∀ w, Local (a w) (b w) (if w=r then 3 else 0) (x w) (y w) (z w))
    (A : ∀ w, a w≤4) (B : ∀ w, b w≤2) (X : ∀ w, x w≤2)
    (T : sum3 b=4) (Y : sum3 y=4) (Z₀ : sum3 z≤6) : False := by
  obtain ⟨u,v,h,g,e⟩ := other r
  have off (w : Z) (p : w≠r) :
      2≤y w ∧ 2≤z w ∧ (y w=2 → b w=2) := by
    have t := R w; rw [ite_eq_right p] at t
    exact outside t (A w) (B w) (X w)
  have := off u h; have := off v g
  rw [perm3 _ h g e] at T Y Z₀
  have t := R r
  rw [ite_eq_left rfl,show y r=0 by omega,show b r=0 by omega] at t
  have := inside t (A r)
  omega

def trace3 (L : List (Box 5)) (k : Fin 5) (i j : Fin 4) (w : Z) :=
  Xij (restrictList L k w) i j

theorem trace_eq (L : List (Box 5)) {i' j' : Fin 4}
    (hi : Zinc.Keeps k i i') (hj : Zinc.Keeps k j j') (ki : k≠i) (kj : k≠j) (ij : i≠j) :
    sum3 (trace3 L k i' j')=Xij L i j+2*count L k i j ∧
    ∀ w, trace3 L k i' j' w ≤ Xij L i j+count L k i j := by
  have u := Spruce.restrict_rib L hi hj ki kj ij
  rw [triple] at u
  exact ⟨u.1,fun w => by rcases three w with rfl|rfl|rfl; exact u.2.1; exact u.2.2.1; exact u.2.2.2⟩

theorem third_first (f : Zinc.Five s i j k l) : Zinc.Five s k i j l := by
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := f
  refine ⟨sk,si,sj,sl,ik.symm,jk.symm,kl,ij,il,jl,?_⟩
  intro t; rcases all t with e|e|e|e|e <;> simp [e]

def Thin (q : Ten) :=
  q.a≤2 ∧ q.d=0 ∧ q.e=0 ∧ q.g=0 ∧ q.h=0 ∧ q.j≤3

theorem thin {p q : Ten} (t : survives p q=true) :
    (p=spoke ∧ (q=cL ∨ q=cR)) ∨ (p=bridge ∧ Thin q) := by
  simp only [survives,Bool.or_eq_true,Bool.and_eq_true,identical_iff] at t
  rcases t with a|⟨b,c⟩
  · exact .inl a
  refine .inr ⟨b,?_⟩
  rcases c with ((rfl|rfl)|rfl)|rfl <;> unfold Thin <;> decide

end Ternary.Merlin
