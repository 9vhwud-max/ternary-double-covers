import Ternary.FirefinchRepair

/-! The protected price with only joint odd crossing repairs, not individual directions. -/
namespace Ternary.Firefinch
open Lower Chart
set_option maxHeartbeats 3310000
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
theorem guarantee (s : Valid X) (p : FlareCut.Balanced A) (q : Weka.Below A)
    (b : X≠[]) (h : BillAt A M X 1) (c : Thread A B X) :
    2^(d-X.length)+1≤mass id A X+mass id M X := by
  cases d with
  | zero =>
    cases X with
    | nil => exact (b rfl).elim
    | cons a _ => exact Fin.elim0 a.1
  | succ d =>
    suffices ∀ {d : Nat} {A M B : List (Box d)} {X : Path (Fin d)},
        Valid X → FlareCut.Balanced A → Weka.Tree A → BillAt A M X 1 → Thread A B X →
        2^(d-X.length)+1≤mass id A X+mass id M X by
      cases X with
      | nil => exact (b rfl).elim
      | cons a Z =>
        obtain ⟨j,u⟩ := a
        obtain ⟨f,t⟩ := List.nodup_cons.mp s
        obtain ⟨Y,rfl⟩ := shrink_path j f
        rw [mass_cut,mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub]
        exact this (original (old_inj j) t) (take_even p _ _) (Weka.child q j u)
          ((Crake.pass p).mp h) (thread_cut c)
    intro n
    induction n with
    | zero =>
      intro A M B X _ _ g t v
      cases X with
      | nil =>
        rw [mass_empty,mass_empty]
        exact (Weka.tree_iff.mp g).1.firm _ _ (Crake.last.mp t) (at_end v)
      | cons a _ => exact Fin.elim0 a.1
    | succ n ih =>
      intro A M B X m u g t v
      cases X with
      | nil =>
        rw [mass_empty,mass_empty,List.length_nil,Nat.sub_zero]
        exact (Weka.tree_iff.mp g).1.firm _ _ (Crake.last.mp t) (at_end v)
      | cons a Z =>
        obtain ⟨j,w⟩ := a
        obtain ⟨f,l⟩ := List.nodup_cons.mp m
        obtain ⟨Y,rfl⟩ := shrink_path j f
        rw [mass_cut,mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub]
        exact ih (original (old_inj j) l) (take_even u _ _)
          (Weka.child (Weka.tree_iff.mp g).2 j w) ((Crake.pass u).mp t) (thread_cut v)

theorem protected_bill (s : Valid X) (p : FlareCut.Balanced A) (q : Weka.Below A)
    (b : X≠[]) (h : Accepts A M X 1) (u : Mends A M Q X 1) (c : Thread A B X) :
    2^(d-X.length)+1 ≤ mass id A X+mass id M X+mass id Q X := by
  have t := guarantee s p q b ((exact_repair h).mp u) c
  rw [mass_cat] at t
  omega

end Ternary.Firefinch
