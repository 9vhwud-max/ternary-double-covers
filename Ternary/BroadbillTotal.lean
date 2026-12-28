import Ternary.BroadbillCarry

/-! The nonpoint budget and its protected form in the original coordinates. -/
namespace Ternary.Broadbill
open Lower Chart
set_option maxHeartbeats 2870000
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
def Funded (A M : List (Box d)) (X : Path (Fin d)) :=
  (2^(d-X.length)+unit (0<mass id A X)≤mass id A X+mass id M X+1) ∧
  ((∃ B, Thread A B X) → 2^(d-X.length)+1≤mass id A X+mass id M X)

theorem paid_end (r : Sealed A []) (t : Outer A M []) : Funded A M [] := by
  have s := end_series r
  have h := end_tests t
  unfold Funded
  rw [mass_empty,mass_empty,List.length_nil,Nat.sub_zero]
  have e : unit (0<A.length)=live A := by
    unfold unit live;split <;> split <;> omega
  rw [e]
  refine ⟨(stages d).plain A M r.even s 1 (by decide) h,?_⟩
  rintro ⟨B,w⟩
  exact firm d A M B r.even s h (at_end w)

theorem funded (s : Valid X) (r : Sealed A X) (t : Outer A M X) : Funded A M X := by
  induction d with
  | zero =>
    cases X with
    | nil => exact paid_end r t
    | cons a _ => exact Fin.elim0 a.1
  | succ d ih =>
    cases X with
    | nil => exact paid_end r t
    | cons a Z =>
      obtain ⟨i,u⟩ := a
      obtain ⟨m,h⟩ := List.nodup_cons.mp s
      obtain ⟨Y,rfl⟩ := shrink_path i m
      have z := ih (original (old_inj i) h) (drop r) (preserves r t)
      unfold Funded
      rw [mass_cut,mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub]
      refine ⟨z.1,?_⟩
      rintro ⟨B,b⟩
      exact z.2 ⟨_,thread_cut b⟩

theorem outside_of_matched (t : Matched A M X) : Outer A M X :=
  fun w a _ => t w a

theorem empty_of_short (s : Valid X) (r : Sealed A X) (t : Matched A M X)
    (w : mass id A X+mass id M X<2^(d-X.length)) : mass id A X=0 := by
  have b := (funded s r (outside_of_matched t)).1
  by_cases z : 0<mass id A X
  · rw [yes z] at b;omega
  omega

theorem zero_marks (q : mass id A X=0) {x : Window d} (z : Along X x) :
    Active.count A x=0 := by
  apply Nat.eq_zero_of_not_pos;intro h
  obtain ⟨b,t,m⟩ := witness h
  have l : Live (At (family id A) X) := by
    refine ⟨read id b,⟨b,t,rfl⟩,?_⟩
    intro e a
    have w := mark_test m e.1
    rw [z e a] at w
    exact w
  have := visible l;omega

end Ternary.Broadbill
