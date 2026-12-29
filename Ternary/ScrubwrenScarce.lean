import Ternary.TrillerPatch

/-! Residual three-edge windows with even rows. -/
namespace Ternary.Scrubwren
open Lower Chart
set_option maxHeartbeats 3810000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail Duskywing Triller DawnCut
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def Scarce (L : List (Box d)) (x : Window d) :=
  duos L (silent x)=3 ∧ boundary L x=0

theorem fact (e : silent x b c≠0) : silent x b c=1 ∧ Dark b x ∧ Dark c x ∧ Mark b c x := by
  unfold silent at e ⊢
  split at e
  · rename_i h
    rw [ite_eq_left h]
    unfold Mark lit
    unfold lit at e
    exact ⟨by omega,h.1,h.2,by omega⟩
  contradiction

theorem even (p : Scarce L x) (m : b∈L) : total L (silent x b)%2=0 := by
  have t : total L (silent x b)%2≤boundary L x := member (residue L x) m
  rw [p.2] at t
  omega

theorem keep_perm {A : List (Box d)} (p : L.Perm A) (x : Window d) :
    duos L (silent x)=duos A (silent x) := by
  induction p with
  | nil => rfl
  | cons a r ih => rw [duos,duos,total_perm r,ih]
  | swap a b V => simp only [duos,total_cons,DawnCut.sym x a b];omega
  | trans _ _ ih ij => exact ih.trans ij

end Ternary.Scrubwren
