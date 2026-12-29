import Ternary.TreetopBalance

/-! The two other neighbours exist and are distinct. -/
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
theorem degree_two (h : CometCore.Twice L) (v : Five L x) (u : b∈L) (w : c∈L)
    (m : lit x b c=1) : total L (lit x b)=2 := by
  obtain ⟨A,q⟩ := front u w (by rintro rfl;have := off v.1 u;omega)
  rw [total_perm q,total_cons,total_cons,off v.1 u,m,(balanced h v q m).1]

theorem equal_at (n : total A (lit x b)=1) (k : a∈A) (t : lit x b a=1)
    (j : u∈A) (z : u≠a) : lit x b u=0 := by
  have h := bit x b u
  exact Classical.byContradiction fun w => z (single k t n j (by unfold Mark;omega))

theorem distinct (h : CometCore.Twice L) (v : Five L x) (q : L.Perm (b::c::A))
    (m : lit x b c=1) (k : a∈A) (w : lit x b a=1) (f : lit x c a=1) : False := by
  obtain ⟨j,l,n⟩ := balanced h v q m
  have sub (u) (z : u∈A) : u∈L :=
    q.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ z))
  apply no_two n (fun u z => off v.1 (sub u z))
  intro u z
  have e := Sandgrouse.row_even h u x
  rw [total_perm q,total_cons,total_cons,litSwap x u b,litSwap x u c] at e
  by_cases r : u=a
  · subst u;omega
  rw [equal_at j k w z r,equal_at l k f z r] at e
  omega

theorem neighbours (h : CometCore.Twice L) (v : Five L x) (q : L.Perm (b::c::A))
    (m : lit x b c=1) :
    ∃ r s B, A.Perm (r::s::B) ∧ lit x b r=1 ∧ lit x c s=1 ∧ r≠s := by
  obtain ⟨j,l,_⟩ := balanced h v q m
  obtain ⟨r,k,u⟩ := witness (show total A (lit x b)≠0 by omega)
  obtain ⟨s,w,z⟩ := witness (show total A (lit x c)≠0 by omega)
  have f : lit x b r=1 := Nat.le_antisymm (bit ..) (Nat.pos_of_ne_zero u)
  have g : lit x c s=1 := Nat.le_antisymm (bit ..) (Nat.pos_of_ne_zero z)
  have p : r≠s := by rintro rfl;exact distinct h v q m k f g
  obtain ⟨B,e⟩ := front k w p
  exact ⟨r,s,B,e,f,g,p⟩

end Ternary.Treetop
