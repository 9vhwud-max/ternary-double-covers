import Ternary.CrakeBill

/-! Both test levels and their prices after arbitrary combinations of cuts. -/
namespace Ternary.Crake
open Lower Chart
set_option maxHeartbeats 3300000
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
/-- Residual tests including points at level zero, nonpoints alone at level one. -/
def BillAt (A M : List (Box d)) (X : Path (Fin d)) (e : Nat) :=
  ∀ x, Along X x → (e=0 ∨ External X x) → Bill A M X x

variable {e : Nat}

theorem last : BillAt A M [] e ↔ CheckAt A M e := by
  constructor
  · intro h w b
    apply (terminal _ _ _).mp
    apply h w (by simp [Along])
    rcases b with t|⟨i,v⟩
    · exact .inl t
    exact .inr ⟨i,by simp [Free],v⟩
  intro h w _ b
  apply (terminal _ _ _).mpr
  apply h w
  rcases b with t|⟨i,_,v⟩
  · exact .inl t
  exact .inr ⟨i,v⟩

theorem pass (p : FlareCut.Balanced L) :
    BillAt L U ((j,u)::relabel (old j) X) e ↔
    BillAt (takeCut L j u) (takeCut U j u) X e := by
  constructor
  · intro h w a b
    apply (cut p U w j u X).mp
    apply h _ (lift_along a j u)
    rcases b with t|⟨k,f,z⟩
    · exact .inl t
    exact .inr ⟨old j k,lift_free f j u,(old_window _ _ _ _).trans z⟩
  intro h w a b
  obtain ⟨x,t,rfl⟩ := unlift a
  apply (cut p U x j u X).mpr
  apply h x t
  rcases b with v|v
  · exact .inl v
  exact .inr (Elepaio.outside v)

theorem budget (s : Valid X) (p : FlareCut.Balanced A)
    (q : Weka.Below A) (l : X=[] → Weka.Result A) (k : e≤1) (h : BillAt A M X e) :
    2^(d-X.length)+unit (0<mass id A X) ≤ mass id A X+mass id M X+e := by
  have base {n : Nat} {B N : List (Box n)} (g : Weka.Result B) (a : BillAt B N [] e) :
      2^(n-([] : Path (Fin n)).length)+unit (0<mass id B []) ≤ mass id B []+mass id N []+e := by
    have t := g.plain N e k (last.mp a)
    unfold Enough live at t
    rw [mass_empty,mass_empty,List.length_nil,Nat.sub_zero]
    unfold unit
    split <;> split at t <;> omega
  induction d with
  | zero =>
    cases X with
    | nil => exact base (l rfl) h
    | cons b _ => exact Fin.elim0 b.1
  | succ d ih =>
    cases X with
    | nil => exact base (l rfl) h
    | cons b Z =>
      obtain ⟨j,u⟩ := b
      obtain ⟨f,c⟩ := List.nodup_cons.mp s
      obtain ⟨Y,rfl⟩ := shrink_path j f
      obtain ⟨g,t⟩ := Weka.tree_iff.mp (Weka.child q j u)
      rw [mass_cut,mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub]
      exact ih (original (old_inj j) c) (take_even p j u) t (fun _ => g) ((pass p).mp h)

end Ternary.Crake
