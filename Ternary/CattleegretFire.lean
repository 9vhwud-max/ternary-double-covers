import Ternary.CattleegretHoles

/-! On a quiet matched path any shortage fires at a prescribed star. -/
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
theorem witness (A : List (Box d)) (J : List (Fin d)) (x : Window d)
    (h : hits A J x%2=1) : ∃ i, i∈J ∧ Weka.Pressure A i x := by
  apply Classical.byContradiction
  intro e
  have g : hits A J x=0 := by
    clear h
    induction J with
    | nil => rfl
    | cons i J ih =>
      have m : ¬Weka.Pressure A i x := fun a => e ⟨i,List.mem_cons_self,a⟩
      have b := ih (by
        rintro ⟨k,t,v⟩
        exact e ⟨k,List.mem_cons_of_mem _ t,v⟩)
      unfold hits at b ⊢
      rw [total_cons,no m,b]
  omega

theorem fired (s : Valid X) (p : FlareCut.Balanced A) (q : Quiet A X) (g : Matched A M X)
    (y : mass id A X+mass id M X<2^(d-X.length)) :
    ∃ i, (i,none)∈X ∧ Fires A X i := by
  obtain ⟨h,z⟩ := Cattleegret.shortage s p q (outside_of_matched g) y
  obtain ⟨x,t,v⟩ := gap h
  obtain ⟨i,m,e⟩ := Cattleegret.witness A _ x (Wheatears.odd s p z (signal h z g t v))
  exact ⟨i,starts X i m,x,t,e⟩

theorem points (s : Valid X) (p : FlareCut.Balanced A) (q : Quiet A X) (g : Matched A M X)
    (e : ¬Trogon.Starred X) :
    2^(d-X.length)≤mass id A X+mass id M X := by
  apply Nat.le_of_not_lt
  intro c
  obtain ⟨i,t,_⟩ := fired s p q g c
  exact e ⟨i,t⟩

end Ternary.Cattleegret
