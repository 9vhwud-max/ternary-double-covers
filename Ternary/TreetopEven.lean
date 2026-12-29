import Ternary.PlumetailReach

/-! No Eulerian graph here has exactly two edges. -/
namespace Ternary.Treetop
open Lower Chart
set_option maxHeartbeats 3910000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
def Five (L : List (Box d)) (x : Window d) : Prop :=
  count L x=0 ∧ duos L (lit x)=5

theorem bit (x : Window d) (b c : Box d) : lit x b c≤1 := by unfold lit;omega

theorem off (e : count L x=0) (m : b∈L) : lit x b b=0 := by
  have t : oddHit x b≤count L x := member _ m
  rw [lit,loop]
  exact Nat.eq_zero_of_le_zero (Nat.le_trans t (Nat.le_of_eq e))

theorem find_edge (h : duos A (lit x)≠0) :
    ∃ b∈A, ∃ c∈A, lit x b c=1 := by
  induction A with
  | nil => exact False.elim (h rfl)
  | cons a A ih =>
    rw [duos] at h
    by_cases v : total A (lit x a)=0
    · obtain ⟨b,k,c,z,m⟩ := ih (by omega)
      exact ⟨b,List.mem_cons_of_mem _ k,c,List.mem_cons_of_mem _ z,m⟩
    obtain ⟨b,k,z⟩ := witness v
    exact ⟨a,List.mem_cons_self ..,b,List.mem_cons_of_mem _ k,
      Nat.le_antisymm (bit ..) (Nat.pos_of_ne_zero z)⟩

theorem no_two (n : duos A (lit x)=2)
    (e : ∀ b∈A, lit x b b=0) (p : ∀ b∈A, total A (lit x b)%2=0) : False := by
  obtain ⟨b,k,c,z,m⟩ := find_edge (show duos A (lit x)≠0 by omega)
  obtain ⟨B,r⟩ := front k z (by rintro rfl;have := e b k;omega)
  have f := p b k
  have g := p c z
  rw [total_perm r,total_cons,total_cons,e b k,m] at f
  rw [total_perm r,total_cons,total_cons,litSwap x c b,m,e c z] at g
  rw [count_perm r,duos,total_cons,duos,m] at n
  omega

end Ternary.Treetop
