import Ternary.GliderwingCuts

/-! A canonical cover attaining the face lower bound. -/
namespace Ternary.Gliderwing
open Cycle Lift
set_option maxHeartbeats 6590000
set_option maxRecDepth 6596

open Rustywing Amberwing Greenbrow
variable {d : Nat}

def slice (a : Hue) (d : Nat) := front (.omitOne a) (cuts a d)

def exampleList (d : Nat) := slice 0 d ++ slice 1 d ++ slice 2 d

theorem simple_slice (i : Hue) (b : Box (d+1)) (h : b ∈ slice i d) :
    Canonical (unpack b) :=
  ⟨i,cons_label rfl (label i d) b h⟩

theorem all_flat (d : Nat) (b : Box (d+1)) (h : b ∈ exampleList d) :
    Canonical (unpack b) := by
  simp only [exampleList,List.mem_append] at h
  rcases h with (k|k)|k
  · exact simple_slice 0 b k
  · exact simple_slice 1 b k
  · exact simple_slice 2 b k

theorem count (d : Nat) : (exampleList d).length = 3*2^d := by
  simp only [exampleList,slice,List.length_append,len_front,size]
  omega

theorem double (d : Nat) : Double (exampleList d) := by
  intro x
  simp only [exampleList,slice,count_join,count_front,unit,Nat.mul_one]
  rcases hues x.1 with h|h|h <;> rw [h] <;> decide

theorem sharp (d : Nat) :
    ∃ L : List (Box (d+1)), Double L ∧ (∀ b∈L, Simple (unpack b)) ∧ 2*L.length=3*2^(d+1) := by
  refine ⟨exampleList d,double d,fun b h => Or.inl (all_flat d b h),?_⟩
  rw [count,Nat.pow_succ]
  omega

end Ternary.Gliderwing
