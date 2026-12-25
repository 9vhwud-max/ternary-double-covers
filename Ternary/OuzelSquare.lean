import Ternary.OuzelFill

/-! A Latin square of order two from twelve lower bounds and one total. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {A : List (Box 6)} {i j k l r s : Fin 6}

set_option maxHeartbeats 4200000 in
theorem Frame.latin (D : Frame A i j k l r s) (B : Seed A) (z : count A i k r=5) :
    Latin A i j k l r s := by
  have low := D.low B
  have hik := B.fill low D.toLayout
  have hil := B.fill low D.toLayout.second
  have hjk := B.fill low D.toLayout.flip
  have hjl := B.fill low D.toLayout.flip.second
  have hri := B.fill low D.toLayout.rotate
  rw [count12 A r i k,count23 A i r k,count12 A r i l,count23 A i r l] at hri
  have hrj := B.fill low D.toLayout.rotate.second
  rw [count12 A r j k,count23 A j r k,count12 A r j l,count23 A j r l] at hrj
  have hsi := B.fill low D.toLayout.rotate.flip
  rw [count12 A s i k,count23 A i s k,count12 A s i l,count23 A i s l] at hsi
  have hsj := B.fill low D.toLayout.rotate.flip.second
  rw [count12 A s j k,count23 A j s k,count12 A s j l,count23 A j s l] at hsj
  have hkr := B.fill low D.toLayout.rotate.rotate
  rw [count23 A k r i,count12 A k i r,count23 A k r j,count12 A k j r] at hkr
  have hks := B.fill low D.toLayout.rotate.rotate.second
  rw [count23 A k s i,count12 A k i s,count23 A k s j,count12 A k j s] at hks
  have hlr := B.fill low D.toLayout.rotate.rotate.flip
  rw [count23 A l r i,count12 A l i r,count23 A l r j,count12 A l j r] at hlr
  have hls := B.fill low D.toLayout.rotate.rotate.flip.second
  rw [count23 A l s i,count12 A l i s,count23 A l s j,count12 A l j s] at hls
  have n := rank3 D.toLayout
  rw [B.t] at n
  refine ⟨D,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

end Ternary.Ouzel
