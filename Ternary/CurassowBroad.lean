import Ternary.CurassowPair

/-! Every open slot of a star child varies in each omission class. -/
namespace Ternary.Curassow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird

/-- Every omission class at the source must vary at the target. -/
def broad (A : List (Box d)) (i j : Fin d) := ∀ v : Fin 3, ∀ s : Side,
  ∃ b∈A, axis b i=.omitOne v ∧ axis b j≠s

def Middle (A : List (Box d)) (t : Nat) := ∃ i j k : Fin d,
  i.val<t ∧ j.val=t ∧ t<k.val ∧ broad A i j ∧ broad A i k

theorem under_row {i j : Fin d} {B : List (Box d)} (m : B ⊆ Row L)
    (e : broad B i j) : broad L i.succ j.succ := by
  intro v s
  obtain ⟨b,t,x,y⟩ := e v s
  obtain ⟨c,u,rfl⟩ := List.mem_map.mp (m t)
  exact ⟨c,u,x,y⟩

theorem under_middle {t} {B : List (Box d)} (m : B ⊆ Row L)
    (e : Middle B t) : Middle L (t+1) := by
  obtain ⟨i,j,k,a,b,c,x,y⟩ := e
  exact ⟨i.succ,j.succ,k.succ,Nat.succ_lt_succ a,by simp [b],
    Nat.succ_lt_succ c,under_row m x,under_row m y⟩

theorem triple_star (e : Even L) (k : DoubleSide L) {w}
    (h : firstBit (Row L) w=1) : Triple L w := by
  have a : total L (vol (d:=d+1) (none,w))=2*carry L w := by
    rw [crop_total,pair_nil k];simp
  rw [double_sum k] at a
  have b : carry L w%2≠0 := by unfold firstBit sheet low at h;omega
  exact all_colours e b (by rw [pair_nil k];simp [Active,bit])

theorem broad_star (e : Even L) (k : DoubleSide L)
    (h : OpenAxis (firstBit (Row L)) j) : broad L 0 j.succ := by
  intro v s
  obtain ⟨w,q,x⟩ := h s
  obtain ⟨b,u,a,g⟩ := triple_star e k q v
  refine ⟨b,u,a,?_⟩
  change axis b.2 j≠s
  intro y
  have z := mark_axis g j
  rw [y] at z;omega

end Ternary.Curassow
