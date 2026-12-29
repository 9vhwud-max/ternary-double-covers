import Ternary.RosyfinchBranch

/-! Every projected list is star-lit after paying only these exceptions. -/
namespace Ternary.Rosyfinch
open Lower Chart
set_option maxHeartbeats 3620000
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
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird Meadowlark
variable {E F : List (Box (r+k))} {I : List (Fin (r+k))} {Z : List (Window (r+k))}

theorem distinct {f : Fin d → Fin (d+1)} (h : (J.map f).Nodup) : J.Nodup := by
  induction J with
  | nil => simp
  | cons i J ih =>
    rw [List.map_cons,List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun m => h.1 (List.mem_map.mpr ⟨i,m,rfl⟩),ih h.2⟩

theorem descend (f : LowStar r b c) (m : I.length=r) (n : I.Nodup)
    (p : FlareCut.Balanced E) (t : Leaks E F I Z) :
    Charge b 0 c k E.length F.length Z.length := by
  induction k with
  | zero =>
    simpa only [Charge,Nat.pow_zero,Nat.zero_mul,Nat.mul_one,Nat.add_zero,Nat.one_mul]
      using f _ _ _ _ p m n t
  | succ k ih =>
    obtain ⟨j,K,rfl⟩ := missing (d:=r+k) (J:=I) (by omega)
    rw [List.length_map] at m
    have nd : K.Nodup := distinct n
    have y (u : Cut) := ih m nd (take_even p j u) (branch t u)
    exact Mistletoebird.add _ _ _ (Hawkfinch.balance E j)
      (Hawkfinch.balance F j) (rows_sum Z j) (fun v => y (some v)) (y none)

theorem exact_bound (f : LowStar r b c) (a : ExactFloor r (b+e))
    (m : I.length=r) (n : I.Nodup) (p : Double E) (t : Leaks E F I Z) :
    Charge b e c k E.length F.length Z.length := by
  induction k with
  | zero =>
    have u := a _ p
    simp only [Charge,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
    omega
  | succ k ih =>
    obtain ⟨j,K,rfl⟩ := missing (d:=r+k) (J:=I) (by omega)
    rw [List.length_map] at m
    have nd : K.Nodup := distinct n
    have y (v : Fin 3) := ih m nd (restrict_double p j v) (branch t (some v))
    have s := descend f m nd (take_even (of_double p).balanced j none) (branch t none)
    exact Mistletoebird.add _ _ _ (Hawkfinch.balance E j)
      (Hawkfinch.balance F j) (rows_sum Z j) y s

end Ternary.Rosyfinch
