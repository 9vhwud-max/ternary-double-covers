import Ternary.JasmineCollectBudget

/-! Add the row estimates without requiring symmetry. -/
namespace Ternary.JasmineCollect
open Cycle Lift
set_option maxHeartbeats 19070000
set_option maxRecDepth 19076

open Lower Chart
open JasmineSignal JasmineScale JasminePrice
open GentianLedger (kept_eq)
open GentianVariance (singles)
open HyacinthVertex HyacinthSampling
variable {n r l j D c q H t : Nat} {B C : Box n} {A L : List (Box n)}
variable {g : Box n → Box n → Bool} {x : Window n}
open JasmineQuota
theorem collect (p : Rows D c q g A) (h : 0<r) (u : r*(j+l)≤D)
    (t : ∀ B∈A, singles B≤l*r^2) (s : ∀ B∈L, B∈A) (H : Nat) :
    2^j*c*total L (fun B => cap H B (A.filter (g B)))≤
    q*(2^j*c)*H*total L (fun B => over H B (A.filter (g B)))+H*budget L := by
  unfold budget
  induction L with
  | nil => simp
  | cons B L ih =>
    have b := s B (by simp)
    have w := ih (fun C m => s C (by simp [m]))
    obtain ⟨v,e⟩ := p _ b
    have z := JasmineCut.ratio h u (t B b)
      (U:=A.filter (g B)) (v:=v) (c:=c) (q:=q)
      (fun C a => (e C (List.mem_filter.mp a).1 (List.mem_filter.mp a).2)) H
    rw [total_cons,total_cons,total_cons,Nat.mul_add,Nat.mul_add (q*_*H),Nat.mul_add H,
      Nat.add_add_add_comm (q*_*H*_)]
    exact Nat.add_le_add z w

end Ternary.JasmineCollect
