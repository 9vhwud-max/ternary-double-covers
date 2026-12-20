import Ternary.ReuseFanBox
import Ternary.OffsetTripleStrict

/-! Completion cover lower bounds, irrespective of the number of islands,
the external ranks, or the reuse of a completing box in other roles. -/
namespace Ternary.Active.Refine.Foot.Offset.Carrier.FF
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}
  {K : Window d → Nat}

variable {b : Box d} {B : List (Box d)}

private theorem row (f : Box d → Nat) (m : b ∈ B) : f b ≤ total B f := by
  induction B with
  | nil => contradiction
  | cons c C ih =>
    rw [total_cons]
    rcases List.mem_cons.mp m with h|h
    · rw [h]; omega
    have := ih h; omega

theorem point_bound (w : Five L) (h : Covers L B) (x : Window d) :
    atRisk L x * load L x ≤ 2*total B (fun b => sumI (fun i => cost L b i x)) := by
  by_cases n : atRisk L x = 1 ∧ load L x ≠ 0
  case neg =>
    have c := atRisk_bin L x
    have e : atRisk L x = 0 ∨ load L x = 0 := by omega
    rcases e with e|e <;> simp [e]
  rw [n.1,Nat.one_mul]
  have t := star_cap L x; have q := cap w x
  have s := size_spec w n.2
  have low : load L x ≤ 2*((3+crowd L x)*stars L x) := by
    rw [bill_size w,ite_eq_left s.1]
    have a : crowd L x = 4 ∨ crowd L x = 5 := by omega
    rcases a with a|a <;> rw [a] at t ⊢ <;> simp <;> omega
  have f (i : Fin d) : (3+crowd L x)*primary L x i ≤ total B (fun b => cost L b i x) := by
    by_cases e : primary L x i = 0
    · simp [e]
    obtain ⟨b,m,u⟩ := h i x ⟨n.1,n.2,e⟩
    apply Nat.le_trans _ (row _ m)
    obtain ⟨p,z,l⟩ := site u.1
    simp [primary,z,l,vote,p,cost,used,u]
  have g := sumI_mono f
  rw [sumI_mul,sumI_swap B (fun i b => cost L b i x)] at g
  exact Nat.le_trans low (Nat.mul_le_mul_left 2 g)

theorem ledger (cov : Double L) (w : Five L) (h : Covers L B) :
    1080*4^d + 104*census 1 1 (single L) + 9*residual L ≤
      1080*(2^d*L.length) + 72*(2^d * total B capacity) := by
  have u := census_mono 1 1 (point_bound w h)
  rw [census_mul,census_total 1 1 B (fun x b => sumI (fun i => cost L b i x))] at u
  have p := total_le B (fun b => census 1 1 (fun x => sumI (fun i => cost L b i x)))
    (fun b => 2^d * (4 * capacity b)) (by
      intro b _
      rw [Nat.mul_comm (2^d)]
      exact per_box w b)
  rw [total_scale B (fun b => 4*capacity b),total_scale B capacity,Nat.mul_left_comm _ 4] at p
  have a := settlement cov w
  unfold subtotal at a
  omega

theorem strictCap (cov : Double L) (w : Five L) (h : Covers L B) :
    15*2^d < total B capacity + 15*L.length := by
  have u := ledger cov w h
  have s := compulsory cov
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_left_comm _ 15,←Nat.mul_pow,show 2*2=4 by decide,Nat.mul_add,Nat.mul_left_comm _ 15]
  omega

theorem identities (cov : Double L) (w : Five L) (h : Covers L B) :
    5*2^d < B.length + 5*L.length := by
  have u := strictCap cov w h
  have t := total_le B capacity (fun _ => 3) (fun b _ => Nat.min_le_left _ _)
  rw [total_const] at t
  omega

theorem enough (cov : Double L) (w : Five L) (h : Covers L B)
    (small : total B capacity ≤ 15) : 2^d ≤ L.length := by
  have := strictCap cov w h; omega

end Ternary.Active.Refine.Foot.Offset.Carrier.FF
