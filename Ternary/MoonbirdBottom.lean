import Ternary.StarchaserTests

/-! Retaining all low-bit mass in the normalized even lane. -/
namespace Ternary.Moonbird
open Lower Chart
set_option maxHeartbeats 5310000
set_option maxRecDepth 5316

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush
open Pitohui
open Starchaser

/-- Renormalize for the fixed singleton slots. -/
def sweep (e : Sheet d) (t : Bool) (A : List (Box d)) (g : Nat → Nat) :=
  2^singles e*scan e t (sheet A g)

theorem sweep_fixed {E : Sheet (d+1)} {s : Side} (h : Fit E B) (q : E.1=some s)
    (t : Bool) (g : Nat → Nat) :
    sweep E t B g=2*sweep E.2 t (Row B) g := fixed_lane h q t g

theorem sweep_free {E : Sheet (d+1)} (h : Fit E B) (q : E.1=none)
    (t : Bool) (g : Nat → Nat) :
    sweep E t B g=sweep E.2 (!t) (Row B) (shift g)+
    (sweep E.2 t (crop (some 0) B) g+sweep E.2 t (crop (some 1) B) g+
     sweep E.2 t (crop (some 2) B) g) := by
  unfold sweep
  rw [free_lane h q,singles,q]
  simp only [Nat.add_zero,Nat.mul_add]

theorem sweep_zero (e : Sheet d) (A : List (Box d)) (t : Bool) :
    sweep e t A (shift low)=0 := by simp [sweep,zero_sheet,scan_zero]

theorem bottom (h : Fit e A) :
    sweep e false A low=census 1 1 (sheet A low) ∧ sweep e true A low=0 := by
  induction d with
  | zero => simp [sweep,singles,scan,census,lamp]
  | succ d ih =>
    cases a : e.1 with
    | some s =>
      obtain ⟨x,y⟩ := ih (fit_row h)
      rw [sweep_fixed h a,sweep_fixed h a,fixed_total (fit_const h a) low rfl
        (by intro;unfold low;omega),x,y]
      simp
    | none =>
      have p (v : Fin 3) := ih (fit_crop h v)
      rw [sweep_free h a,sweep_free h a,pair_count (fit_free h a)]
      simp [sweep_zero,zero_sheet,census_const,p 0,p 1,p 2]

end Ternary.Moonbird
