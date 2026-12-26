import Ternary.MurreBound

/-! Exact price of the edge completion, without asserting optimality. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

theorem resident_count (P : List (Point k)) (A : List (Box d)) (h : A.length ≤ P.length) :
    (place P A).length = A.length := by
  induction A generalizing P with
  | nil => simp [place]
  | cons a A ih =>
    cases P with
    | nil => simp at h
    | cons p P => rw [place,List.length_cons,List.length_cons,ih P (by simpa using h)]

theorem edge_weight (E : List (Box k)) (h : Dims E) :
    weight (tally E) = 2 * E.length := by
  induction E with
  | nil => exact (total_const (grid k) 0).trans (by simp)
  | cons b E ih =>
    obtain ⟨_,p,q,e⟩ := h b List.mem_cons_self
    have z := ih (fun a m => h a (List.mem_cons_of_mem b m))
    have y : tally (b::E) = fun x => (pin p x + pin q x) + tally E x :=
      funext (fun x => by rw [tally_head,e])
    unfold weight at *
    rw [y,total_plus,total_plus,site_sum,site_sum,z,List.length_cons];omega

theorem edge_count (P : List (Point d)) (F : Point d → List (Box k)) :
    (repairs P F).length = total P (fun p => (F p).length) := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    change (stack (F p) p ++ repairs P F).length = _
    rw [List.length_append,total_cons,ih,stack,List.length_map]

theorem invoice (A : List (Box d)) (fit : A.length ≤ 3^k) (F : Point d → List (Box k))
    (r : ∀ p, Dims (F p)) (c : Double (place (grid k) A ++ repairs (grid d) F)) :
    2 * (place (grid k) A ++ repairs (grid d) F).length + marks A =
      2*A.length + 2*3^(d+k) := by
  have fit' : A.length ≤ (grid k).length := by rw [grid_size];exact fit
  have t (p : Point d) : 2 * (F p).length + tally A p = 2*3^k := by
    have e : (fun x : Point k => tally (F p) x + tally (place (grid k) A) (glue x p)) =
        fun _ => 2 := by
      funext x
      have z := c (glue x p)
      rw [join_tally,correct,Nat.add_comm] at z
      exact z
    have g := congrArg (total (grid k)) e
    rw [total_plus,total_const,grid_size] at g
    rw [← edge_weight (F p) (r p),← place_sum _ _ fit' p]
    exact g
  have e : (fun p => 2 * (F p).length + tally A p) = fun _ => 2*3^k := funext t
  have y := congrArg (total (grid d)) e
  rw [total_plus,total_const,grid_size,total_scale,Nat.mul_assoc,Nat.mul_comm (3^k),
    ← Nat.pow_add] at y
  rw [List.length_append,resident_count _ _ fit',edge_count,Nat.mul_add,Nat.add_assoc,marks,y]

theorem priced (A : List (Box d)) (k : Nat) (fit : A.length ≤ 3^(k+1))
    (h : ∀ y, tally A y % 2 = 0) :
    ∃ L : List (Box (d+(k+1))), Double L ∧ strip d (k+1) L = A ∧
      2*L.length + marks A = 2*A.length + 2*3^(d+(k+1)) := by
  obtain ⟨F,r,v,t⟩ := engine A k fit h
  exact ⟨_,v,t,invoice A fit F r v⟩

end Ternary.Murre
