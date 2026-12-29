import Ternary.TodyProper

/-! A small double cover descends to a filled critical instance, not just a nonpoint obstruction. -/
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
def Danger (A : List (Box d)) :=
  ∃ n, ∃ D M : List (Box n), ∃ g, Tinamous.Trace D A g ∧ Critical D M

theorem inherit_danger (v : Danger (takeCut L j u)) : Danger L := by
  obtain ⟨n,D,M,g,h,s⟩ := v
  exact ⟨n,D,M,_,.cut j u h,s⟩

theorem sound (p : FlareCut.Balanced A) (w : ¬Danger A) : Good A ∧ Proper A := by
  induction d with
  | zero =>
    refine ⟨fun M h => ?_,?_⟩
    · have t := (Monal.pure p (fun i => Fin.elim0 i)).plain M 0 (by decide) (fills_zero h)
      unfold Enough at t
      omega
    intro M X _ e
    cases X with
    | nil => exact (e rfl).elim
    | cons b _ => exact Fin.elim0 b.1
  | succ d ih =>
    have t := step p (fun i v => ih (take_even p _ _) (fun z => w (inherit_danger z)))
    refine ⟨?_,t⟩
    apply Classical.byContradiction
    intro b
    obtain ⟨M,h⟩ := extract p t b
    exact w ⟨d+1,A,M,id,.same,h⟩

theorem descend (p : FlareCut.Balanced A) (h : Fills A M)
    (z : A.length+M.length<2^d+live A) : Danger A :=
  Classical.byContradiction (fun w => Nat.not_lt_of_ge ((sound p w).1 _ h) z)

theorem double (h : Double A) (z : A.length≤2^d) : Danger A := by
  have m : Mixed A [] := by intro x;rw [h x];rfl
  apply descend (fun x => by rw [h x]) (Quartz.fills m)
  have := Nat.two_pow_pos d
  simp only [List.length_nil,live]
  split <;> omega

theorem not_pure (r : Critical A M) : ∃ i, Solo A i := by
  apply Classical.byContradiction
  intro c
  have v := Jay.tests d A M r.even (fun i y => c ⟨i,y⟩) (Monal.nonpoint (fills_zero r.paid))
  have a := r.active
  have b := r.small
  unfold live at v
  split at v <;> omega

end Ternary.Tody
