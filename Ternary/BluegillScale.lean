import Ternary.BluegillFlat

/-! The dimension and volume estimates interpolate for identical exceptions. -/
namespace Ternary.Bluegill
open Lower Chart
set_option maxHeartbeats 4730000
set_option maxRecDepth 4736

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
open Waterpipit
open Beecreeper
open Treefinch
open Honeyguide
open Sunangel
open Wryneck
open Orangechat
variable {i : Fin (d+1)} {v : Fin 3}

open Roughleg

theorem flat_size (h : Model A B) (w : Flat B) (n : 0<B.length) (r : 0<d) :
    A.length+B.length%2≤2*d+1 := by
  by_cases e : B.length%2=0
  · by_cases f : 0<A.length
    · obtain ⟨t,v,_⟩ := Tilia.profile h.first (flat_even h w n e) f
      have := v.size_upper
      omega
    omega
  obtain ⟨c,m⟩ := List.exists_mem_of_length_pos n
  have u : Elm.Pure (c::A) := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl|q
    · exact h.last _ m
    · exact h.first _ q
  obtain ⟨t,v,_⟩ := Tilia.profile u (flat_odd h w m (by omega)) (by simp)
  have := v.size_upper
  rw [List.length_cons] at this
  omega

theorem scale (j : Nat) : 2^j*j≤3^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    rcases (show j=0 ∨ j=1 ∨ 2≤j by omega) with e|e|e
    · subst j;decide
    · subst j;decide
    have u := Nat.mul_le_mul_left (2^j) e
    grind

theorem offset (h : Model A B) (w : Flat B) (n : 0<B.length) {j : Nat} (r : j<d) :
    A.length≤2*(d-j)*B.length+2*j := by
  have x := flat_size h w n (by omega)
  by_cases e : B.length=1
  · rw [e] at x ⊢
    omega
  have u := Nat.mul_le_mul_left (2*(d-j)) (show 2≤B.length by omega)
  omega

theorem flat_rate (h : Model A B) (w : Flat B) (n : 0<B.length) {j : Nat} (r : j≤d) :
    2^j*A.length≤2^j*(2*(d-j)*B.length)+2*3^j := by
  by_cases e : j=d
  · subst j
    simpa using volume h
  have u := Nat.mul_le_mul_left (2^j) (offset h w n (j:=j) (by omega))
  have v := scale j
  grind

end Ternary.Bluegill
