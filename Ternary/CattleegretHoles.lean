import Ternary.CattleegretQuiet

/-! Inactive short slices are determined by masks even without induction assumptions. -/
namespace Ternary.Cattleegret
open Lower Chart
set_option maxHeartbeats 3290000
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
theorem no_pressure (p : FlareCut.Balanced A) (q : Quiet A X) {x : Window d}
    (b : (i,none)∈X) (h : External X x) : ¬ Weka.Pressure A i x := by
  rintro e
  obtain ⟨k,a,g⟩ := h
  by_cases l : k=i
  · subst k;exact a (List.mem_map.mpr ⟨_,b,rfl⟩)
  exact q k a (joint_solo (Weka.to_joint p ⟨l,x,e,g⟩))

theorem quiet_digit (s : Valid X) (p : FlareCut.Balanced A) (q : Quiet A X)
    (z : mass id A X=0) {x : Window d} (a : Along X x) (h : External X x) :
    CometCore.bit A x=0 := by
  have k : ∀ J : List (Fin d), Within X J → hits A J x=0 := by
    intro J t
    induction J with
    | nil => rfl
    | cons i J ih =>
      have m := no_pressure p q (t i List.mem_cons_self) h
      have e := ih (fun _ v => t _ (List.mem_cons_of_mem _ v))
      unfold hits at e ⊢
      rw [total_cons,no m,e]
  rw [account s p z a,k _ (starts X)]

theorem quiet_net (s : Valid X) (p : FlareCut.Balanced A) (q : Quiet A X) (h : Outer A M X)
    (z : mass id A X=0) : Net M X 1 := by
  intro w a e
  have b := e.resolve_left (by decide)
  have v := h w a b
  unfold Paid NovaCover.mark at v
  rw [ite_eq_left (zero_marks z a),quiet_digit s p q z a b] at v
  omega

theorem shortage (s : Valid X) (p : FlareCut.Balanced A) (q : Quiet A X) (h : Outer A M X)
    (y : mass id A X+mass id M X<2^(d-X.length)) :
    Short M X ∧ mass id A X=0 := by
  have t := budget s p q h
  have z : mass id A X=0 := by
    by_cases b : 0<mass id A X
    · rw [yes b] at t;omega
    omega
  exact ⟨⟨s,quiet_net s p q h z,by omega⟩,z⟩

end Ternary.Cattleegret
