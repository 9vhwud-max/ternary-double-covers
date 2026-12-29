import Ternary.PufflegHub

/-! An all-tests minimal obstruction in which all proper projected repair budgets hold. -/
namespace Ternary.Tody
open Lower Chart
set_option maxHeartbeats 3370000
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
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
open Redstart
open Stilts
open Wheatears
open Cattleegret
open Crake
variable {Q : List (Box d)} {e : Nat}
open Firefinch
open Greatauk
open Crossbill
variable {o : Nat} {D P : List (Box o)} {g : Fin o → Fin d}
/-- Only the all-tests estimate. We do not demand the stronger
induction theorem with exceptional point tests or an extra witness. -/
def Good (A : List (Box d)) :=
  ∀ M, Fills A M → 2^d+live A≤A.length+M.length

def Proper (A : List (Box d)) :=
  ∀ M X, Valid X → X≠[] → BillAt A M X 0 → Crossbill.due A X≤Crossbill.price A M X

theorem at_root (t : Good A) (h : BillAt A M [] 0) :
    Crossbill.due A []≤Crossbill.price A M [] := by
  have a := Crake.last.mp h
  have b := t M (fun w => a w (.inl rfl))
  unfold Crossbill.due Crossbill.flag Crossbill.price
  rw [mass_empty,mass_empty,List.length_nil,Nat.sub_zero]
  unfold live at b
  unfold unit
  split <;> split at b <;> omega

theorem step (p : FlareCut.Balanced L)
    (v : ∀ j u, Good (takeCut L j u) ∧ Proper (takeCut L j u)) : Proper L := by
  intro U X s b h
  cases X with
  | nil => exact (b rfl).elim
  | cons a Z =>
    obtain ⟨j,u⟩ := a
    obtain ⟨e,k⟩ := List.nodup_cons.mp s
    obtain ⟨Y,rfl⟩ := shrink_path j e
    have z := (Crake.pass p).mp h
    have y : Crossbill.due (takeCut L j u) Y ≤
        Crossbill.price (takeCut L j u) (takeCut U j u) Y := by
      by_cases m : Y=[]
      · subst Y;exact at_root (v j u).1 z
      exact (v j u).2 _ _ (original (old_inj j) k) m z
    unfold Crossbill.due Crossbill.flag Crossbill.price
    rw [mass_cut,mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub]
    exact y

structure Critical (A M : List (Box d)) : Prop where
  even : FlareCut.Balanced A
  paid : Fills A M
  active : 0<A.length
  small : A.length+M.length≤2^d
  below : Proper A

theorem extract (p : FlareCut.Balanced A) (t : Proper A) (z : ¬Good A) :
    ∃ M, Critical A M := by
  apply Classical.byContradiction
  intro c
  apply z
  intro M h
  apply Nat.le_of_not_lt
  intro b
  by_cases a : 0<A.length
  · have v : live A≤1 := by unfold live;split <;> decide
    exact c ⟨M,p,h,a,by omega,t⟩
  have q : ∀ i, ¬Solo A i := by
    rintro i ⟨x,y,_⟩
    exact a (List.length_pos_of_mem y)
  have := (Monal.pure p q).plain M 0 (by decide) (fills_zero h)
  unfold Enough at this
  omega

end Ternary.Tody
