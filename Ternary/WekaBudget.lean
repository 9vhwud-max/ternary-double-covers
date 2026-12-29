import Ternary.WekaTree

/-! Nonpoint and odd witness bounds with no rank hypothesis at this dimension. -/
namespace Ternary.Weka
open Lower Chart
set_option maxHeartbeats 3000000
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
open Broadbill Fernbird
theorem safe (r : Guard L ((j,u)::relabel (old j) X))
    (g : Safe L U ((j,u)::relabel (old j) X)) :
    Safe (takeCut L j u) (takeCut U j u) X := by
  rintro w ⟨k,f,y⟩
  have a := g _ ⟨old j k,lift_free f j u,(old_window w j u k).trans y⟩
  cases u with
  | some v => exact pay_fixed L U j v w a
  | none =>
    apply Classical.byContradiction
    intro b
    exact stopped r k f (loss_spoke r.even a b y)

theorem end_price (r : Guard A []) (t : Safe A M []) : Funded A M [] := by
  have s := r.start rfl
  have h := end_tests (A:=A) (M:=M) (fun x _ => t x)
  unfold Funded
  rw [mass_empty,mass_empty,List.length_nil,Nat.sub_zero]
  have e : unit (0<A.length)=live A := by
    unfold unit live;split <;> split <;> omega
  rw [e]
  refine ⟨s.plain M 1 (by decide) h,?_⟩
  rintro ⟨B,w⟩
  exact s.firm M B h (at_end w)

theorem price (s : Valid X) (r : Guard A X) (t : Safe A M X) : Funded A M X := by
  induction d with
  | zero =>
    cases X with
    | nil => exact end_price r t
    | cons a _ => exact Fin.elim0 a.1
  | succ d ih =>
    cases X with
    | nil => exact end_price r t
    | cons a Z =>
      obtain ⟨i,u⟩ := a
      obtain ⟨m,h⟩ := List.nodup_cons.mp s
      obtain ⟨Y,rfl⟩ := shrink_path i m
      have z := ih (original (old_inj i) h) (descend r) (safe r t)
      unfold Funded
      rw [mass_cut,mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub]
      refine ⟨z.1,?_⟩
      rintro ⟨B,b⟩
      exact z.2 ⟨_,thread_cut b⟩

theorem empty (s : Valid X) (r : Guard A X) (t : Safe A M X)
    (w : mass id A X+mass id M X<2^(d-X.length)) : mass id A X=0 := by
  have b := (price s r t).1
  by_cases z : 0<mass id A X
  · rw [yes z] at b;omega
  omega

end Ternary.Weka
