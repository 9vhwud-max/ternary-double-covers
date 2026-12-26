import Ternary.LapwingScore

/-! Even all-pair grids with high triangle pressure at every positive width. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

theorem ap_volume (z : Box d) (h : Wall.AllPair z) :
    total (grid d) (fun x => hit z x) = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have k : Wall.AllPair z.2 ∧ ∃ v, z.1 = Side.omitOne v := by
      rw [Wall.AllPair] at h
      cases v : z.1 with
      | one a => rw [v] at h; contradiction
      | omitOne a => rw [v] at h; exact ⟨h,a,rfl⟩
    obtain ⟨g,a,e⟩ := k
    have step (v : Fin 3) :
        total (grid d) (fun x => hit z (v,x)) = z.1.hit v * 2^d :=
      (total_scale (grid d) (fun x => hit z.2 x) (z.1.hit v)).trans
        (congrArg (fun m => z.1.hit v * m) (ih z.2 g))
    rw [grid,words_step]
    change total ([0,1,2] : List (Fin 3)) (fun v =>
      total (grid d) (fun x => hit z (v,x))) = _
    simp only [total_cons,total_nil,step,e,Nat.pow_succ]
    have l : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases l with rfl|rfl|rfl <;> simp [Side.hit,Nat.mul_two]

def marks (A : List (Box d)) := total (grid d) (tally A)

theorem ap_marks (A : List (Box d)) (h : ∀ z ∈ A, Wall.AllPair z) :
    marks A = 2^d * A.length := by
  change total (grid d) (fun x => total A (fun z => hit z x)) = _
  rw [flip_sum,← total_const]
  induction A with
  | nil => rfl
  | cons z A ih =>
    rw [total_cons,total_cons,ap_volume z (h z List.mem_cons_self)]
    rw [ih (fun w k => h w (List.mem_cons_of_mem z k))]

def EvenAP (A : List (Box d)) : Prop :=
  (∀ z ∈ A, Wall.AllPair z) ∧ (∀ x, tally A x % 2 = 0)

theorem main (n : Nat) : ∃ A : List (Box (n+1)), EvenAP A ∧
    0 < marks A ∧ marks A ≤ 2 * 3^(n+1) ∧
    quota n n * ((n+1)*marks A) ≤ population n n * (6*lines A) := by
  obtain ⟨A,h,s,p,q,r⟩ := obtain_grid n
  have a : marks A ≤ 2 * 3^(n+1) := by
    rw [ap_marks _ h,Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ q
  refine ⟨A,⟨h,s⟩,?_,a,?_⟩
  · rw [ap_marks _ h]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) p
  · calc
      _ ≤ quota n n * ((n+1)*(2 * 3^(n+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
      _ = 6*(quota n n * ((n+1)*3^n)) := by
        rw [Nat.pow_succ,show 6 = 2*3 by decide]; ac_rfl
      _ ≤ 6*(population n n * lines A) := Nat.mul_le_mul_left _ r
      _ = _ := by ac_rfl

end Ternary.Lapwing
