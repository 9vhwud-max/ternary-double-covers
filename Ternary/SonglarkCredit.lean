import Ternary.SonglarkModel

/-! Propagate the terminal credit to every partial assignment. -/
namespace Ternary.Songlark
open Lower Chart
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {n : Nat} {X Y : Path (Fin n)} {u : Cut} {i : Fin n} {f : Fin n → Fin d}
theorem span_credit {I : Type} (B : Pool I) (j : I) : 2*unit (Live B)≤span B j := by
  by_cases w : Live B
  · rw [yes w];exact Rosella.two w j
  rw [no w];simp

theorem prolong (a : X.length<d) (b : X.length<n) (i : Fin n)
    (s : ∀ u, 2^(d-((i,u)::X).length)+2*unit (Live (At (family f A) ((i,u)::X))) ≤
      weight f A M ((i,u)::X)) :
    2^(d-X.length)+2*unit (Live (At (family f A) X)) ≤ weight f A M X := by
  have t := four_mono s
  simp only [List.length_cons,branch_at,four_add,four_mul,taxed f A M X i b] at t
  have y := span_credit (At (family f A) X) i
  change Greylag.four (fun _ => 2^(d-(X.length+1))) + 2*span (At (family f A) X) i ≤ _ at t
  have z : Greylag.four (fun _ => 2^(d-(X.length+1)))=2*2^(d-X.length) := by
    rw [binary a];simp only [Greylag.four];omega
  rw [z] at t
  omega

theorem funded {X : Path (Fin n)} (q : Model f A M) (r : Valid X) :
    2^(d-X.length)+2*unit (Live (At (family f A) X)) ≤ weight f A M X := by
  have m := length_le r
  by_cases w : X.length=n
  · have z := (finish q r w).1
    have y : unit (Live (At (family f A) X)) ≤ unit (0<mass f A X) :=
      Rosella.monotone visible
    unfold weight
    rw [show n-X.length=0 by omega,Nat.pow_zero]
    omega
  obtain ⟨i,b⟩ := can_grow (X:=X) (by omega)
  have k := fits q
  apply prolong (by omega) (by omega) i
  intro u
  exact funded q (valid_more r b u)
termination_by n-X.length
decreasing_by simp only [List.length_cons];omega

theorem reserve (q : Model f A M) (r : Valid X) :
    2^(d-X.length)+toll f A M X = weight f A M X := by
  have := funded q r
  unfold toll;omega

theorem balance (q : Model f A M) (r : Valid X) (e : Free X i) :
    Greylag.four (fun u => toll f A M ((i,u)::X))=2*toll f A M X := by
  have m := length_le (valid_more r e none)
  simp only [List.length_cons] at m
  have a := fits q
  have z := taxed f A M X i (by omega)
  have y (u : Cut) := (reserve q (valid_more r e u)).symm
  simp only [y,List.length_cons,four_add] at z
  have t : Greylag.four (fun _ => 2^(d-(X.length+1)))=2*2^(d-X.length) := by
    rw [binary (by omega : X.length<d)];simp only [Greylag.four];omega
  rw [t,←reserve q r] at z
  omega

end Ternary.Songlark
