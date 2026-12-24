import Ternary.WagtailRows

/-! Odd row cells on a missing edge. Two non-anchor letters suffice at a centre gap. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

def blocked (s : Fin d) (o : Fin d → Z) (i k : Fin d) (v w : Z) :=
  (i=s ∧ w=o k) ∨ (k=s ∧ v=o i)

instance (s : Fin d) (o : Fin d → Z) (i k : Fin d) (v w : Z) :
    Decidable (blocked s o i k v w) := by unfold blocked; infer_instance

def lit (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) (v w : Z) :=
  if blocked s o i k v w then 0 else row L i k j v w % 2

def col (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) (w : Z) :=
  sum3 (fun v => lit L s o i j k v w)

def cells (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :=
  sum3 (col L s o i j k)

theorem lit_rev : lit L s o i j k v w = lit L s o k j i w v := by
  unfold lit; rw [row_symm L i k]
  split <;> split <;> unfold blocked at * <;> grind

theorem cells_rev : cells L s o i j k = cells L s o k j i := by
  simp only [cells,col,sum3]
  simp only [lit_rev (i:=i) (k:=k)]
  omega

theorem lit_le : lit L s o i j k v w ≤ row L i k j v w % 2 := by
  unfold lit; split <;> omega

theorem safe (H : Hub L s o) (ik : i ≠ k) (q : Xij L i k = 0)
    (a : ¬blocked s o i k v w) : points L i k v w = 0 := by
  by_cases e : i=s
  · subst i
    have t : points L s k v w = points L k s w v := by
      unfold points; simp only [Nat.add_comm (wide _ s),Nat.mul_comm (touch _ s v)]
    rw [t]
    exact H.point_free ik.symm ik.symm ((Xij_symm L _ _).trans q) w v
      (fun _ e => a (.inl ⟨rfl,e⟩))
  exact H.point_free ik e q v w (fun t r => a (.inr ⟨t,r⟩))

theorem lit_cost (H : Hub L s o) (D : Distinct i j k) (q : Xij L i k = 0) (v w : Z) :
    3*lit L s o i j k v w ≤ row L i k j v w := by
  unfold lit; split
  · omega
  next e =>
    have := row_large H.double D (safe H D.2.1 q e)
    omega

theorem col_cost (H : Hub L s o) (D : Distinct i j k) (q : Xij L i k = 0) (w : Z) :
    3*col L s o i j k w ≤ sum3 (fun v => row L i k j v w) := by
  have := lit_cost H D q 0 w; have := lit_cost H D q 1 w; have := lit_cost H D q 2 w
  simp only [col,sum3]; omega

theorem col_even_cap (L : List (Box d)) (w : Z)
    (ev : sum3 (fun v => row L i k j v w) % 2 = 0) :
    col L s o i j k w ≤ 2 := by
  have t (v) := lit_le (L:=L) (s:=s) (o:=o) (i:=i) (j:=j) (k:=k) (v:=v) (w:=w)
  have := t 0; have := t 1; have := t 2
  simp only [col,sum3] at ev ⊢; omega

theorem lit_witness (q : 0 < col L s o i j k w) : ∃ v, lit L s o i j k v w = 1 := by
  have p (v) : lit L s o i j k v w ≤ 1 := by unfold lit; split <;> omega
  simp only [col,sum3] at q
  have := p 0; have := p 1; have := p 2
  by_cases t : lit L s o i j k 0 w = 1
  · exact ⟨0,t⟩
  by_cases b : lit L s o i j k 1 w = 1
  · exact ⟨1,b⟩
  exact ⟨2,by omega⟩

end Ternary.Wagtail
