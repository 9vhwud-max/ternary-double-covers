import Ternary.GoawaybirdReplace

/-! Identify the first failed restriction and pay all three letter replacements. -/
namespace Ternary.Goawaybird
open Lower Chart
set_option maxHeartbeats 2890000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill CometInd
variable {x : Window d}
open Trogon Fernbird
theorem now (s : Valid X)
    (r : Sealed L ((j,none)::relabel (old j) X))
    (t : Safe L U ((j,none)::relabel (old j) X))
    (g : Matched L U ((j,none)::relabel (old j) X))
    (c : mass id (singles L j) X=0) (z : ¬Matched (singles L j) (singles U j) X) :
    Burst L U ((j,none)::relabel (old j) X) := by
  refine ⟨j,List.mem_cons_self,?_⟩
  intro v
  rw [first,mass_cut,mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub]
  exact three_prices s r t g c z v

theorem impossible (r : Sealed A []) (g : Matched A M [])
    (c : mass id A [] + mass id M [] < 2^(d-([] : Path (Fin d)).length)) : False := by
  have e := series_floor r.even (end_series r) (M:=M) (fun w => g w (by simp [Along]))
  rw [mass_empty,mass_empty,List.length_nil,Nat.sub_zero] at c
  omega

theorem keep_letter {v : Fin 3} (g : Matched L U ((j,some v)::relabel (old j) X)) :
    Matched (restrictList L j v) (restrictList U j v) X :=
  fun w y => pay_fixed L U j v w (g _ (lift_along y j (some v)))

theorem burst (s : Valid X) (r : Sealed A X) (t : Safe A M X) (g : Matched A M X)
    (w : mass id A X + mass id M X < 2^(d-X.length)) : Burst A M X := by
  induction d with
  | zero =>
    cases X with
    | nil => exact (impossible r g w).elim
    | cons a _ => exact Fin.elim0 a.1
  | succ d ih =>
    cases X with
    | nil => exact (impossible r g w).elim
    | cons a Z =>
      obtain ⟨i,u⟩ := a
      obtain ⟨m,h⟩ := List.nodup_cons.mp s
      obtain ⟨Y,rfl⟩ := shrink_path i m
      have v := original (old_inj i) h
      have c := empty_of_short s r g w
      rw [mass_cut] at c
      rw [mass_cut,mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub] at w
      by_cases b : Matched (takeCut A i u) (takeCut M i u) Y
      · exact inherits (ih v (Broadbill.drop r) (safe_cut r t) b w)
      cases u with
      | some a => exact (b (keep_letter g)).elim
      | none => exact now v r t g c b

end Ternary.Goawaybird
