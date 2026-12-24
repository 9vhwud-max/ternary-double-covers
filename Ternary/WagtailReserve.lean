import Ternary.WagtailDemand

/-! Three-axis reserves, with a rebate whenever an edge of size three meets an edge of size four. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

def slice (p q r : Nat) := rate p - (if p=3 ∧ (q=4 ∨ r=4) then 2 else 0)

def reserve (L : List (Box d)) (i j k : Fin d) :=
  if k=i ∨ k=j then 0 else slice (Xij L i j) (Xij L i k) (Xij L j k)

theorem reserve_rev (L : List (Box d)) (i j k : Fin d) : reserve L i j k = reserve L j i k := by
  unfold reserve slice; rw [Xij_symm L i j]; grind

theorem strip_reserve (P : Strip L i j k) : reserve L i j k = rate (Xij L i j) := by
  simp [reserve,slice,P.left,P.right,P.dist.2.1.symm,P.dist.2.2.symm]

theorem fork_reserve (D : Distinct i j k) (q : Xij L i k = 0) :
    forkPay (Xij L i j) (Xij L j k) (count L i j k) =
      reserve L i j k + reserve L j k i + 2*count L i j k := by
  rw [reserve,reserve,Xij_symm L k i,Xij_symm L j i,q]
  rw [ite_eq_right (show ¬(k=i ∨ k=j) from fun e => e.elim D.2.1.symm D.2.2.symm),
    ite_eq_right (show ¬(i=j ∨ i=k) from fun e => e.elim D.1 D.2.1)]
  unfold slice forkPay discount rate
  split <;> split <;> split <;> omega

def Sound (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :=
  Six (offer L s o) i j k ≤ Six (reserve L) i j k + 4*size3 L i j k

theorem cycle12 (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    Sound L s o i j k ↔ Sound L s o j i k := by
  unfold Sound; rw [six12 _ i j,six12 _ i j,size12 _ i j]

theorem cycle23 (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    Sound L s o i j k ↔ Sound L s o i k j := by
  unfold Sound; rw [six23 _ i j,six23 _ i j,size23 _ i j]

theorem reduce (D : Distinct i j k)
    (h : offer L s o i j k + offer L s o j i k + offer L s o i k j ≤
      reserve L i j k + reserve L j k i + reserve L i k j + 2*count L i j k) :
    Sound L s o i j k := by
  unfold Distinct at D
  unfold Sound Six size3
  rw [ite_eq_left D,offer_rev L s o k j i,offer_rev L s o k i j,offer_rev L s o j k i,
    reserve_rev L j i k,reserve_rev L k i j,reserve_rev L k j i]
  omega

theorem strip_cap (H : Hub L s o) (P : Strip L i j k) (a : 0 < Xij L i j) :
    Sound L s o i j k := by
  apply reduce P.dist
  have b := base_cells H P.dist
  have c := base_cells H P.rev.dist
  have g := P.joint H
  rw [strip_offer P a,strip_offer P.rev (by rw [Xij_symm L j]; exact a),
    shut L s o (i:=i) (j:=k) (k:=j) (fun e => by omega),strip_reserve P]
  omega

theorem two_cap (D : Distinct i j k) (q : Xij L i k = 0)
    (a : 0 < Xij L i j) (b : 0 < Xij L j k) (s : Fin d) (o : Fin d → Z) :
    Sound L s o i j k := by
  apply reduce D
  rw [fork_offer D q a b,fork_reserve D q,
    shut L s o (i:=j) (j:=i) (k:=k) (fun e => by omega),
    shut L s o (i:=i) (j:=k) (k:=j) (fun e => by omega)]
  omega

end Ternary.Wagtail
