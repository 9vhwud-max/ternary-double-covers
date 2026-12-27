import Ternary.XantusQuartet

namespace Ternary.Xantus
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Skua Dotterel Hoatzin
variable {d a z t : Nat} {L R : List (Box d)} {b e : Box d}
  {I J : List (Fin d)} {c v : Window d} {i j : Fin d} {x y : Ink}

/-! Comparison on the clean core, including positions with no marks. -/

section
def shifts (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  total J (fun i => if gap L v i=0 then 0 else 1)

theorem fraction (h : Cell L J v) (hp : 0<halfAt L v) :
    J.length ≤ 2*halfAt L v*shifts L J v+(2*halfAt L v-1)*drift L J v := by
  have hh (i : Fin d) (hi : i∈J) :
      gap L v i^2≤halfAt L v^2*(if gap L v i=0 then 0 else 1) := by
    split
    · rename_i hz; simp [hz]
    rw [Nat.mul_one]
    exact Nat.pow_le_pow_left (alternatives h hi).1 2
  have hs := total_le J _ _ hh
  rw [total_scale] at hs
  have hx : variation L J v≤halfAt L v^2*shifts L J v := hs
  have ht := forced h
  apply Nat.le_of_mul_le_mul_left _ hp
  grind

theorem on_marked (h : Double L) (hv : shares I c v) (hp : 0<halfAt L v) :
    Cell L (core L I c) v := by
  refine ⟨h,?_,?_⟩
  · intro i hi w hw
    exact ((core_iff L I c i).mp hi).2 _ (hv.trans (hw.restrict (core_sub L I c)))
  intro i hi
  apply Option.ne_none_iff_exists'.mp
  intro he
  have := (on_clean h hv hi he).1
  rw [twice h] at this
  omega

theorem transfer (P Q : Nat) {k : Nat} {f : Weight d} (hk : 1≤k) (h : Double L)
    (hn : I.Nodup) (c : Window d)
    (none : ∀ v, halfAt L v=0 → f v=0)
    (full : ∀ v, Cell L (core L I c) v → 0<halfAt L v → f v≤Vireo.out k L (core L I c) v) :
    2^k*panel P Q I c f ≤ panel P Q I c (countAt L) := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (panel_le P Q I c ?_))
    (Vireo.panel_tail P Q hk (all_pair L I c) (core_sub L I c) (core_nodup L hn c))
  intro v hv
  by_cases hp : 0<halfAt L v
  · exact full _ (on_marked h hv hp) hp
  simp [none v (by omega)]

theorem tail_variation (P Q : Nat) {k : Nat} (hk : 1≤k) (h : Double L)
    (hn : I.Nodup) (c : Window d) :
    2^k*panel P Q I c (scarce k L (core L I c)) ≤ panel P Q I c (countAt L) := by
  apply transfer P Q hk h hn c
  · intro v he; simp [scarce,shortfall,he]
  exact fun _ hv _ => inclusion hv _
end

/-! Rare failure of a linear number of uneven lines. -/

section
def flat (r : Nat) (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  if 0<halfAt L v ∧ halfAt L v≤r ∧ 4*r*shifts L J v≤J.length then 1 else 0

theorem not_flat {u p r s k : Nat} (hp : 0<p) (hr : p≤r)
    (hs : 4*r*s≤u) (h : u≤2*p*s+(2*p-1)*t) (hu : 128*r^2*k<u) :
    8*u*k<t^2 := by
  have hb := Nat.mul_le_mul_right s hr
  have hd := Nat.mul_le_mul_right t (show 2*p-1≤2*r by omega)
  have hf : u≤4*r*t := by grind
  have hx := Nat.pow_le_pow_left hf 2
  have hy := Nat.mul_lt_mul_of_pos_right hu (show 0<u by omega)
  apply Nat.lt_of_not_ge
  intro ht
  have := Nat.mul_le_mul_left (16*r^2) ht
  grind

theorem tail_shifts (P Q : Nat) {r k : Nat} (hk : 1≤k) (h : Double L)
    (hn : I.Nodup) (c : Window d) (hu : 128*r^2*k<(core L I c).length) :
    2^k*panel P Q I c (flat r L (core L I c)) ≤ panel P Q I c (countAt L) := by
  apply transfer P Q hk h hn c
  · intro v he; simp [flat,he]
  intro v hv hp
  unfold flat
  split
  · rename_i hc
    have ht := not_flat hp hc.2.1 hc.2.2 (fraction hv hp) hu
    unfold drift at ht
    simp [Vireo.out,ht]
  omega
end

/-! An even grid (not a double cover) attaining the local estimates. -/

section
def sample : List (Box 3) :=
  [(.omitOne 1,.omitOne 1,.omitOne 1,()),
   (.omitOne 1,.omitOne 2,.omitOne 2,()),
   (.omitOne 2,.omitOne 1,.omitOne 2,()),
   (.omitOne 2,.omitOne 2,.omitOne 1,()),
   (.omitOne 1,.omitOne 0,.omitOne 0,()),
   (.omitOne 0,.omitOne 1,.omitOne 0,()),
   (.omitOne 0,.omitOne 0,.omitOne 1,())]

def atOrigin (L : List (Box 3)) :=
  let v : Window 3 := (some 0,some 0,some 0,())
  let J : List (Fin 3) := [0,1,2]
  (countAt L v,total J (crossed (units L v)),total J (balanced L v),
    Vireo.diameter L J v,variation L J v,drift L J v,shifts L J v,shortfall L J v)

theorem example_even : ∀ x y z : Fin 3, countAt sample (some x,some y,some z,())%2=0 := by
  decide +kernel

theorem attained : atOrigin sample=(4,24,3,2,0,1,0,6) := by rfl
end

end Ternary.Xantus
