import Ternary.HawkowlPacket

/-! A half bound for pinned components in a set of windows. -/
namespace Ternary.Hawkowl
open Lower Chart
set_option maxHeartbeats 3760000
set_option maxRecDepth 4096

open scoped Classical
open Torrentduck Shortwing Coalcrest
variable {d : Nat} {x : Window d} {s : Cut} {q : Window d}
noncomputable def ind (G : Window d → Prop) (x : Window d) : Nat := if G x then 1 else 0

theorem enum (G : Window d → Prop) :
    ((grid d).filter (fun x => decide (G x))).length=census 1 1 (ind G) := by
  rw [← total_grid]
  generalize grid d=V
  induction V with
  | nil => rfl
  | cons x V ih =>
    by_cases h : G x <;> simp [ind,h,total_cons,ih,Nat.add_comm]

theorem bound {G K : Window d → Prop} (q : Window d)
    (l : ∀ x, G x → K x) (h : ∀ x y, Step q x y → G x → K y)
    (b : ∀ x, G x → ∃ R, R x ∧ Pin q R ∧ Stable q G R) :
    2*census 1 1 (ind G)≤census 1 1 (ind K) := by
  rw [← enum,← enum]
  let V := (grid d).filter fun x => decide (K x)
  have p : V.Nodup := List.filter_sublist.nodup (grid_nodup d)
  have w : ∀ f, Sparse f G → ∀ x, x∉V → run q f x=0 := by
    intro f a x m
    exact supported h _ a x (fun z => m (List.mem_filter.mpr ⟨grid_mem x,by simp [z]⟩))
  have r : V.filter (fun x => decide (G x))=(grid d).filter (fun x => decide (G x)) := by
    unfold V
    rw [List.filter_filter]
    apply congrArg (fun u => (grid d).filter u)
    funext y
    by_cases z : G y
    · simp [z,l y z]
    simp [z]
  rw [← r]
  apply half (linear_run q) grid_mem (orth q) p w
  intro x u
  obtain ⟨R,m,n,o⟩ := b _ u
  exact ⟨R,m,packet n o⟩

end Ternary.Hawkowl
