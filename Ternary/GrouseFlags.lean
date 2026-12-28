import Ternary.GrouseRanks

/-! Detecting J from the complement of a rank-three projection. -/
namespace Ternary.Grouse
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


/-- Flags for a parent that actually occurs in the indicated letter plane. -/
theorem rails (f : Frame L s u a b c t j) {x : Box 6} (p : x∈L) (e : ht x s u=1) :
    (pairs x-bit x s=1 → bit x c=1) ∧
    (pairs x-bit x s=2 → bit x c=0) ∧
    (pairs x-bit x s=3 → bit x t=0 ∧ bit x j=0) ∧
    (3≤pairs x-bit x s → bit x a=1 ∧ bit x b=1 ∧ bit x c=1) := by
  obtain ⟨k,l,r⟩ := J_flags f p e
  have z := J_back f x
  have y := surface f.sep x
  have := Kestrel.bits x a; have := Kestrel.bits x b; have := Kestrel.bits x c
  have := Kestrel.bits x t; have := Kestrel.bits x j
  have h : 3≤pairs x-bit x s → 3≤back s t j x := by omega
  refine ⟨?_,?_,?_,?_⟩ <;> intro d <;> omega

theorem located (f : Frame L s u a b c t j) {x : Box 6} (p : x∈L)
    (e : ht x s u=1) (k : 3≤pairs x-bit x s) (i' : s≠i) (z : bit x i=0) :
    i=t ∨ i=j := by
  obtain ⟨A,B,C⟩ := (rails f p e).2.2.2 k
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r⟩ := f.sep
  rcases r i with r|r|r|r|r|r
  · exact False.elim (i' r.symm)
  · rw [r] at z; omega
  · rw [r] at z; omega
  · rw [r] at z; omega
  · exact .inl r
  exact .inr r

theorem other_pair (h : Double L) (n : Violet.Minimum L s u)
    {x : Box 6} (p : x∈L) (e : ht x s u=1)
    (k : pairs x-bit x s=3) (st : s≠t) (sj : s≠j) (tj : t≠j)
    (bt : bit x t=0) (bj : bit x j=0) : Slot L true s t j u := by
  obtain ⟨a,b,c,l,r,f⟩ := frame_of_minimum h n
  rcases located f p e (by omega) st bt with rfl|rfl <;>
    rcases located f p e (by omega) sj bj with rfl|rfl <;>
    first | exact False.elim (tj rfl) | exact ⟨a,b,c,f⟩ | exact ⟨a,b,c,f.ij⟩

end Ternary.Grouse
