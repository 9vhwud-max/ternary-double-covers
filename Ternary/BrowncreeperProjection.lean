import Ternary.BrowncreeperMask

/-! Each cut outside the transversal preserves service on all four children. -/
namespace Ternary.Browncreeper
open Lower Chart
set_option maxHeartbeats 3490000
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
theorem erase_name {J : List (Fin (d+1))} (n : j ∉ J) :
    ∃ K : List (Fin d), J=K.map (old j) := by
  induction J with
  | nil => exact ⟨[],rfl⟩
  | cons k J ih =>
    obtain ⟨i,rfl⟩ := old_onto j k (fun e => n (by rw [e];exact List.mem_cons_self))
    obtain ⟨K,rfl⟩ := ih (fun m => n (List.mem_cons_of_mem _ m))
    exact ⟨i::K,rfl⟩

theorem missing {J : List (Fin (d+1))} (n : J.length<d+1) :
    ∃ j, ∃ K : List (Fin d), J=K.map (old j) := by
  apply Classical.byContradiction
  intro b
  have l : List.finRange (d+1) ⊆ J := by
    intro j _
    exact Classical.byContradiction (fun u => b ⟨j,erase_name u⟩)
  have r := (List.nodup_finRange _).length_le_of_subset l
  rw [List.length_finRange] at r
  omega

/-- A lower bound in dimension r for lists serving every unmarked row. -/
def Floor (r b : Nat) := ∀ A : List (Box r), Lit A → b≤A.length

theorem projects {r b : Nat} (floor : Floor r b) (k : Nat)
    {A : List (Box (r+k))} {J : List (Fin (r+k))}
    (n : J.length≤r) (h : Served A J) : b*2^k≤A.length := by
  induction k with
  | zero => simpa using floor _ (lit h)
  | succ k ih =>
    obtain ⟨j,K,rfl⟩ := missing (d:=r+k) (J:=J) (by omega)
    rw [List.length_map] at n
    have y := four_mono (fun u => ih n (outside h u))
    rw [Hawkfinch.balance] at y
    simp only [Greylag.four] at y
    rw [Nat.pow_succ,←Nat.mul_assoc]
    omega

theorem transversal {r b : Nat} (floor : Floor r b) (k : Nat)
    {A Q : List (Box (r+k))} {J : List (Fin (r+k))}
    (n : J.length≤r) (p : FlareCut.Balanced A) (h : Meets A Q J) :
    b*2^k≤A.length+2*Q.length := by
  have t := projects floor k n (twice p h)
  rw [List.length_append,List.length_append] at t
  omega

end Ternary.Browncreeper
