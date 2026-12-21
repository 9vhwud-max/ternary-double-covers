import Ternary.RiseSeries

/-! Compare the profile coefficients separately on every actual rank. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Rise
open Lower Chart SupportCode Joint Boost Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {D : List (Dual.Pair d)} {x : Window d}

private theorem succ_tri (d : Nat) (hd : 1 ≤ d) : tri d = tri (d-1) + (d-1) := by
  cases d with
  | zero => contradiction
  | succ n => rfl

private theorem rank0 (hd : 9 ≤ d) :
    edgePrice d 0 + 1050 * (60 * (if 0 = 0 then 1 else 0)) ≤
      1050 * (6 * raw d 0 + beta d * (3 - 0)) := by
  have f : Pattern (tariff (area d) 0) (0+(d-0)) 3 3 3 := by
    intro t ht
    simp only [tariff,area,show 0 ≤ 3 by decide,ite_true]
    repeat' first | omega | split
  have g : Pattern (fun t => 25200*border d t + border d (t+1)*Step.score 0)
      (0+(d-0)) 0 0 25200 := by
    intro t ht
    simp only [border,show Step.score 0 = 0 by rfl]
    repeat' first | omega | split
  unfold edgePrice raw beta
  rw [inside f,inside g]
  have := succ_tri d (by omega)
  simp <;> omega

private theorem rank1 (hd : 9 ≤ d) :
    edgePrice d 1 + 1050 * (60 * (if 1 = 0 then 1 else 0)) ≤
      1050 * (6 * raw d 1 + beta d * (3 - 1)) := by
  have f : Pattern (tariff (area d) 1) (0+(d-1)) 4 4 1 := by
    intro t ht
    simp only [tariff,area,show 1 ≤ 3 by decide,ite_true]
    repeat' first | omega | split
  have g : Pattern (fun t => 25200*border d t + border d (t+1)*Step.score 1)
      (0+(d-1)) 0 25200 8400 := by
    intro t ht
    simp only [border,show Step.score 1 = 8400 by rfl]
    repeat' first | omega | split
  unfold edgePrice raw beta
  rw [inside f,inside g]

  simp <;> omega

private theorem rank2 (hd : 9 ≤ d) :
    edgePrice d 2 + 1050 * (60 * (if 2 = 0 then 1 else 0)) ≤
      1050 * (6 * raw d 2 + beta d * (3 - 2)) := by
  have f : Pattern (tariff (area d) 2) (0+(d-2)) 5 2 0 := by
    intro t ht
    simp only [tariff,area,show 2 ≤ 3 by decide,ite_true]
    repeat' first | omega | split
  have g : Pattern (fun t => 25200*border d t + border d (t+1)*Step.score 2)
      (0+(d-2)) 25200 12600 0 := by
    intro t ht
    simp only [border,show Step.score 2 = 12600 by rfl]
    repeat' first | omega | split
  unfold edgePrice raw beta
  rw [inside f,inside g]

  simp <;> omega

private theorem rank3 (hd : 9 ≤ d) :
    edgePrice d 3 + 1050 * (60 * (if 3 = 0 then 1 else 0)) ≤
      1050 * (6 * raw d 3 + beta d * (3 - 3)) := by
  have f : Pattern (tariff (area d) 3) (0+(d-3)) 3 0 0 := by
    intro t ht
    simp only [tariff,area,show 3 ≤ 3 by decide,ite_true]
    repeat' first | omega | split
  have g : Pattern (fun t => 25200*border d t + border d (t+1)*Step.score 3)
      (0+(d-3)) 18900 0 0 := by
    intro t ht
    simp only [border,show Step.score 3 = 18900 by rfl]
    repeat' first | omega | split
  unfold edgePrice raw beta
  rw [inside f,inside g]

  simp <;> omega

private theorem rankLarge {k : Nat} (hk : 4 ≤ k) (kd : k ≤ d) :
    edgePrice d k = 0 := by
  have f : Pattern (fun t => 25200*border d t + border d (t+1)*Step.score k)
      (0+(d-k)) 0 0 0 := by
    intro t ht
    simp [border,show d ≠ t+2 by omega,show d ≠ t+1+2 by omega]
  unfold edgePrice
  rw [inside f]; simp

theorem comparison (hd : 9 ≤ d) (k : Nat) (kd : k ≤ d) :
    edgePrice d k + 1050 * (60 * (if k = 0 then 1 else 0)) ≤
      1050 * (6 * raw d k + beta d * (3 - k)) := by
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ 4≤k by omega) with rfl|rfl|rfl|rfl|h
  · exact rank0 hd
  · exact rank1 hd
  · exact rank2 hd
  · exact rank3 hd
  simp [rankLarge h kd,show k≠0 by omega]

theorem boost (cov : Double L) (hd : 9 ≤ d) :
    108*tri d + 60*C L 0 ≤ 6*Boost.gain L + beta d * total L rate + 108*d + 36 := by
  have r := total_le L _ _ (fun b _ => comparison hd (pairs b) (pairs_le b))
  simp only [total_plus,total_scale] at r
  have a := lower_raw L
  have t := upper_edge cov
  unfold C rate
  omega

end Ternary.Active.Refine.Foot.Offset.Free.Rise
