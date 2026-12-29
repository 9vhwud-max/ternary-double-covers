import Ternary.ScrubwrenScarce

/-! After stripping, both residual spokes are unique. -/
namespace Ternary.Scrubwren
open Lower Chart
set_option maxHeartbeats 3810000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail Duskywing Triller DawnCut
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem sides (p : Scarce L x) (u : b∈L) (v : c∈L) (m : silent x b c=1) :
    ∃ A, L.Perm (b::c::A) ∧ total A (silent x b)=1 ∧
    total A (silent x c)=1 ∧ duos A (silent x)=0 := by
  have e : b≠c := by
    intro e
    subst c
    exact Nat.zero_ne_one ((diag x b).symm.trans m)
  obtain ⟨A,q⟩ := front u v e
  have r := even p u
  have s := even p v
  have t := p.1
  rw [total_perm q,total_cons,total_cons,diag,m] at r
  rw [total_perm q,total_cons,total_cons,diag,DawnCut.sym x c b,m] at s
  rw [keep_perm q,duos,total_cons,duos,m] at t
  exact ⟨A,q,by omega,by omega,by omega⟩

theorem only_one {A : List (Box d)} (w : a∈A) (g : silent x b a=1)
    (e : total A (silent x b)=1) {k : Box d} (z : k∈A) (v : silent x b k=1) : k=a := by
  apply Classical.byContradiction
  intro p
  obtain ⟨B,r⟩ := front z w p
  rw [total_perm r,total_cons,total_cons,v,g] at e
  omega

end Ternary.Scrubwren
