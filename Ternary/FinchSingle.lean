import Ternary.FinchPrice

/-! Solitary and double edges in the support graph. -/
namespace Ternary.Finch
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie

theorem single_paid (H : Hub L s o) (P : Strip L i j k) (a : 0<Xij L i j) :
    net L s o i j k+net L s o j i k ≤
      single (Xij L i j) (base s i+base s j) (count L i j k) := by
  rw [net_strip P,net_strip P.rev,strip_offer P a,
    strip_offer P.rev (by rw [Xij_symm L j]; exact a)]
  have q := base_cells H P.dist
  have r := base_cells H P.rev.dist
  unfold single
  split
  · next e => have := Nuthatch.tiny H P e.1 e.2; omega
  split
  · next z =>
      have v : i≠s := by intro e; simp [base,e] at z
      have w : j≠s := by intro e; simp [base,e] at z
      have := ordinary_sum H P v w; omega
  have := P.joint H; omega

theorem single_budget (H : Hub L s o) (P : Strip L i j k)
    (a : 0<Xij L i j) : Budget L s o i j k := by
  apply budget_of
  rw [net_zero L s o (i:=i) (j:=k) (k:=j) (fun e => by omega)]
  simpa [price,charge3,mark,present,P.left,P.right,a] using single_paid H P a

theorem fork_budget (D : Distinct i j k) (q : Xij L i k=0) (a : 0<Xij L i j)
    (b : 0<Xij L j k) (s : Fin d) (o : Fin d → Z) : Budget L s o i j k := by
  apply budget_of
  rw [net_fork D q a b,net_zero L s o (i:=j) (j:=i) (k:=k) (fun e => by omega),
    net_zero L s o (i:=i) (j:=k) (k:=j) (fun e => by omega)]
  simp [price,present,a,b,q,charge3,wage]

end Ternary.Finch
