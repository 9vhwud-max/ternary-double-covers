import Ternary.SailSparse
import Ternary.AuroraDense

/-! Counting incidences only on coordinates with at least
seventeen singletons. The condition is hereditary on fixed faces. -/
namespace Ternary.Sail
open Lower Chart DawnMix HaloAxis HaloLiftAxis Active CometInd SupportCode Beacon
open Active.Refine.Foot.Offset.Carrier Quartz
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box d)} {r : Nat}

open AuroraDense

def tag (i : Fin d) (b : Box d) := 2-size (axis b i)
def crowded (A : List (Box d)) (b : Box d) (i : Fin d) :=
  if 17 ≤ total A (tag i) then tag i b else 0
def Scattered (A : List (Box d)) := ∀ b ∈ A, sumI (crowded A b) ≤ 1

theorem singleSide {b : Box d} {i : Fin d} (h : tag i b=0) :
    ∃ j, axis b i=.omitOne j := by
  unfold tag at h
  cases e : axis b i with
  | one v =>
    rw [e,(by decide : ∀ j, size (.one j)=1) v] at h;omega
  | omitOne v => exact ⟨v,rfl⟩

theorem ordinary (h : ∀ b ∈ A, sumI (fun i => tag i b) ≤ 1) : Scattered A := by
  intro b m
  exact Nat.le_trans (sumI_mono (g:=fun i => tag i b) (fun i => by
    unfold crowded;split <;> omega)) (h b m)

variable {A : List (Box (d+1))}
theorem down (p : Scattered A) (i : Fin (d+1)) (v : Fin 3) :
    Scattered (restrictList A i v) := by
  intro b m
  obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
  have y := p c (List.mem_filter.mp k).1
  rw [AuroraDense.split _ i] at y
  refine Nat.le_trans (sumI_mono ?_) (show sumI (fun j => crowded A c (skip i j)) ≤ 1 by omega)
  intro j
  have z : total (restrictList A i v) (tag j) ≤ total A (tag (skip i j)) := by
    rw [restrict_total]
    apply total_le;intro a _
    have t : (axis a i).hit v ≤ 1 := by cases axis a i <;> simp [Side.hit] <;> grind
    simp only [tag,AuroraDense.side]
    exact Nat.le_trans (Nat.mul_le_mul_right _ t) (by simp)
  unfold crowded
  rw [show tag j (shrink c i)=tag (skip i j) c by rw [tag,tag,AuroraDense.side]]
  split <;> split <;> omega

theorem entry (f : Fin d → Nat) (j : Fin d) : f j ≤ sumI f := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ n => rw [AuroraDense.split _ j];omega

theorem isolated (p : Scattered A) (big : ∀ j, total A (tag j)=0 ∨ 17 ≤ total A (tag j))
    (i : Fin (d+1)) : Ray.Pairs (singles A i) := by
  intro j b m
  obtain ⟨c,g,w⟩ := List.mem_flatMap.mp m
  obtain ⟨nz,rfl⟩ := List.mem_replicate.mp w
  change tag i c ≠ 0 at nz
  have same (k) : crowded A c k = tag k c := by
    have := member (tag k) g
    have := big k
    unfold crowded;split <;> omega
  have t := p c g
  rw [AuroraDense.split _ i,same] at t
  have e := Sail.entry (fun u => crowded A c (skip i u)) j
  rw [same] at e
  apply singleSide
  rw [tag,AuroraDense.side]
  change tag (skip i j) c=0;omega

end Ternary.Sail
