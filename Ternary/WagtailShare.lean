import Ternary.WagtailJoint

/-! An even budget for both projections of a single edge. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

def rate (m : Nat) := 2*(m/2)
def base (s j : Fin d) := if j=s then 1 else 0
def bonus (s : Fin d) (o : Fin d → Z) (j k : Fin d) (w : Z) :=
  if j=s ∧ w=o k then 1 else 0

theorem bonus_sum (s : Fin d) (o : Fin d → Z) (j k : Fin d) :
    sum3 (bonus s o j k) = base s j := by
  rcases three (o k) with e|e|e <;> by_cases t : j=s <;> simp [sum3,bonus,base,e,t]

theorem Strip.active (P : Strip L i j k) (H : Hub L s o)
    (h : j=s → w ≠ o k) (c : 0 < col L s o i j k w) : 3 ≤ loadAt L i j k w := by
  obtain ⟨v,hv⟩ := lit_witness c
  have p := lit_cost H P.dist P.left v w
  rw [hv,P.only H v w h,face_flip] at p
  exact Nat.le_trans p (total_le L _ _ fun b _ => mul_le_hit b i v _)

theorem Strip.ordinary (P : Strip L i j k) (H : Hub L s o)
    (r : j=s → w ≠ o k) (t : i=s → w ≠ o k) :
    col L s o i j k w + col L s o j i k w ≤ rate (loadAt L i j k w) := by
  have p := col_even_cap (s:=s) (o:=o) (i:=i) (j:=j) (k:=k) L w
    (by rw [P.col_sum H w r]; omega)
  have q := col_even_cap (s:=s) (o:=o) (i:=j) (j:=i) (k:=k) L w
    (by rw [P.rev.col_sum H w t]; omega)
  have a := P.active H r
  have b := P.rev.active H t
  rw [load_rev L j i] at b
  have c := P.paid H r t
  unfold rate
  by_cases x : 0 < col L s o i j k w
  · by_cases y : 0 < col L s o j i k w
    · have := c x y; omega
    · have := a x; omega
  · by_cases y : 0 < col L s o j i k w
    · have := b y; omega
    · omega

theorem col_blocked (s : Fin d) (o : Fin d → Z) (j k : Fin d) (L : List (Box d)) :
    col L s o s j k (o k) = 0 := by
  have e (v : Z) : blocked s o s k v (o k) := .inl ⟨rfl,rfl⟩
  simp [col,sum3,lit,e]

theorem Strip.column (P : Strip L i j k) (H : Hub L s o) (w : Z) :
    col L s o i j k w + col L s o j i k w ≤
      rate (loadAt L i j k w) + bonus s o j k w + bonus s o i k w := by
  by_cases t : j=s ∧ w=o k
  · obtain ⟨e,f⟩ := t; subst j; subst w
    have y : bonus s o s k (o k) = 1 := by simp [bonus]
    rw [col_blocked,y]
    have := P.col_limit H (o k); unfold rate; omega
  by_cases r : i=s ∧ w=o k
  · obtain ⟨e,f⟩ := r; subst i; subst w
    have g := P.rev.col_limit H (o k)
    rw [load_rev L j s] at g
    have y : bonus s o s k (o k) = 1 := by simp [bonus]
    rw [col_blocked,y]
    unfold rate; omega
  have := P.ordinary H (w:=w) (fun e f => t ⟨e,f⟩) (fun e f => r ⟨e,f⟩)
  omega

theorem Strip.joint (P : Strip L i j k) (H : Hub L s o) :
    cells L s o i j k + cells L s o j i k ≤
      rate (Xij L i j) + 2*count L i j k + base s j + base s i := by
  have a := P.column H 0
  have b := P.column H 1
  have c := P.column H 2
  have x := bonus_sum s o j k
  have y := bonus_sum s o i k
  have z := load_sum L P.dist
  simp only [cells,sum3,rate] at a b c x y z ⊢
  omega

end Ternary.Wagtail
