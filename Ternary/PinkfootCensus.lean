import Ternary.PinkfootThird

/-! Sum over actual occurrences, including repeated boxes. -/
namespace Ternary.Pinkfoot
open Lower Chart
set_option maxHeartbeats 3790000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail Duskywing
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem duo_le {f g : Box d → Box d → Nat}
    (h : ∀ b∈L, ∀ c∈L, f b c≤g b c) : duos L f≤duos L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a A ih =>
    have sub : ∀ b∈A, b∈a::A := fun _ v => List.mem_cons_of_mem _ v
    rw [duos,duos]
    exact Nat.add_le_add (total_le _ _ _ (fun c v => h a (List.mem_cons_self ..) c (sub c v)))
      (ih (fun b u c v => h b (sub b u) c (sub c v)))

noncomputable def flags (L : List (Box d)) (x : Window d) :=
  duos L (fun b c => ind (Clean L b c) x)

theorem edge_sum (h : Double L) :
    2*census 1 1 (flags L)≤2^d*CometInd.edges L := by
  unfold flags CometInd.edges
  rw [allPairs (fun x b c => ind (Clean L b c) x),← scale,← scale]
  exact duo_le (fun b _ c _ => clean_half h b c)

theorem counted (h : Double L) (p : Thin L x) : 3≤flags L x := by
  rw [← p.2]
  apply duo_le
  intro b u c v
  unfold ind
  by_cases m : Mark b c x
  · rw [ite_eq_left (link (Sandgrouse.partial_of_full h) p u v m),show lit x b c=1 from m];exact Nat.le_refl _
  have t : lit x b c=0 := by unfold Mark lit at m;unfold lit;omega
  omega

theorem triples (h : Double L) :
    6*census 1 1 (ind (Thin L))≤2^d*CometInd.edges L := by
  have u (x) : 3*ind (Thin L) x≤flags L x := by
    by_cases p : Thin L x
    · simpa [ind,p] using counted h p
    simp [ind,p]
  have e := census_mono 1 1 u
  rw [census_mul] at e
  have := edge_sum h
  omega

end Ternary.Pinkfoot
