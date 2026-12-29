import Ternary.BerrypeckerSplit

/-! Four of the five pentagon edges are spared. -/
namespace Ternary.Berrypecker
open Lower Chart
set_option maxHeartbeats 3950000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
theorem spare_perm (L : List (Box d)) {B : List (Box d)} (h : A.Perm B) (x : Window d) :
    duos A (spared L x)=duos B (spared L x) := by
  induction h with
  | nil => rfl
  | cons a r ih => rw [duos,duos,total_perm r,ih]
  | swap a b V =>
    have s : spared L x a b=spared L x b a := by rw [spared,spared,litSwap,symmetry]
    simp only [duos,total_cons,s]
    omega
  | trans _ _ ih ij => exact ih.trans ij

theorem spare_edges (k : Ring L x a b c r s) :
    5≤duos L (spared L x)+paid L x a b+paid L x b c+paid L x c r+
      paid L x r s+paid L x s a := by
  obtain ⟨⟨A,p⟩,i,j,l,n,g⟩ := k
  rw [spare_perm L p,symmetry L x s a]
  rw [litSwap x s a] at g
  have e : spared L x a b+spared L x b c+spared L x c r+spared L x r s+
      spared L x a s≤duos (a::b::c::r::s::A) (spared L x) := by
    simp only [duos,total_cons]
    omega
  have t (u v) : spared L x u v+paid L x u v=lit x u v :=
    Nat.sub_add_cancel (bound_entry ..)
  have := t a b
  have := t b c
  have := t c r
  have := t r s
  have := t a s
  omega

theorem at_five (h : CometCore.Twice L) (v : Five L x) : Gyrfalcon.cost L x≤1 := by
  obtain ⟨a,b,c,r,s,k⟩ := cycle h v
  have u (a b) : paid L x a b≤Trumpeter.fee L x a b := by
    unfold paid ind
    split
    next t => simp [Trumpeter.fee,t.2.2 v]
    exact Nat.zero_le _
  have := u a b
  have := u b c
  have := u c r
  have := u r s
  have := u s a
  have := single_bill h v k
  have := spare_edges k
  have := split_bill L L x
  have := v.2
  change duos L (paid L x)≤1
  omega

theorem at_three (v : Thin L x) : Gyrfalcon.cost L x=0 := by
  have t (a b) : ¬Charge L a b x := fun z => z.2.1 v
  have z (A : List (Box d)) : duos A (fun _ _ => 0) = 0 := by
    induction A with
    | nil => rfl
    | cons a A ih => rw [duos,total_const,ih];simp
  simp only [Gyrfalcon.cost,ind,t,ite_eq_right,not_false_eq_true,z]

end Ternary.Berrypecker
