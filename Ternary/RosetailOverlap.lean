import Ternary.EmutailExtract

/-! Restrictions for two side types that meet. -/
namespace Ternary.Rosetail
open Cycle Lift
set_option maxHeartbeats 6610000
set_option maxRecDepth 6616

open Rustywing Amberwing Greenbrow Nightbird Emutail
variable {d : Nat} {L : List Tile} {b : Tile}

theorem different (a t : Hue) (f : a≠t) : ∃ i : Hue, i≠a ∧ i≠t := by
  revert a t
  decide

theorem pair_pair (h : Exact d L) (s : Symmetric L) (k : b∈L)
    {a t : Hue} (v : 0 < pairs b a) (w : 0 < pairs b t) (f : a≠t) :
    pairs b a ≤ 1 := by
  obtain ⟨i,j,l⟩ := different a t f
  exact single_copy h s k v w (by simp [f]) (i:=i)
    (by simp [Side.hit,j]) (by simp [Side.hit,l])

theorem one_pair (h : Exact d L) (s : Symmetric L) (k : b∈L)
    {a t : Hue} (v : 0 < ones b a) (w : 0 < pairs b t) (f : a≠t) :
    ones b a ≤ 1 ∧ pairs b t ≤ 1 := by
  have q : (Side.omitOne t).hit a = 1 := by simp [Side.hit,f]
  have p : (Side.one a).hit a = 1 := by simp [Side.hit]
  exact ⟨single_copy h s k v w (by simp) p q,single_copy h s k w v (by simp) q p⟩

theorem absent (h : Exact d L) (s : Symmetric L) (k : b∈L)
    {a t i : Hue} (v : 0 < pairs b a) (w : 0 < pairs b t) (f : a≠t)
    (j : i≠a) (l : i≠t) : ones b i = 0 := by
  exact third_side (c:=.one i) h s k v w (by simp [f]) (by simp) (by simp)
    (i:=i) (by simp [Side.hit,j]) (by simp [Side.hit,l]) (by simp [Side.hit])

theorem repeated (h : Exact d L) (s : Symmetric L) (k : b∈L)
    {a : Hue} (v : 2 ≤ pairs b a) : Canonical b := by
  refine ⟨a,?_⟩
  intro t m
  cases t with
  | one i =>
    change i=a
    by_cases f : i=a
    · exact f
    have w : 0 < ones b i := List.count_pos_iff.mpr m
    have q := one_pair h s k w (Nat.lt_of_lt_of_le (by decide : 0<2) v) f
    omega
  | omitOne i =>
    change i=a
    by_cases f : i=a
    · exact f
    have w : 0 < pairs b i := List.count_pos_iff.mpr m
    have q := pair_pair h s k (Nat.lt_of_lt_of_le (by decide : 0<2) v) w (Ne.symm f)
    omega

end Ternary.Rosetail
