import Ternary.TanagerTransfer

/-! The final row is short by 64. Strict bounds through dimension nine. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul cut_ge mod32)
variable {A : List (Box 6)} {L : List (Box 7)} {M : List (Box 8)}

theorem three8 (h : Double M) (a : C M 0=0) (b : C M 1=3) :
    67632≤784*C M 1+832*C M 2+608*C M 3+384*C M 4+160*C M 5 := by
  have r := transfer (b:=2758) (k:=16) (P:=fee 105 82 68 40 16 0)
    (fun A g p => by
      have u := (paid7 g).2.2.1 p
      unfold index at u; unfold fee; omega)
    (fun A g p => by
      have u := (paid7 g).2.2.2 p
      unfold index at u; unfold fee; omega)
    h a b
  rw [distribute] at r; omega

theorem eight : Depth 8 319 := by
  intro M h
  have u := ticks Egret.eight h
  by_cases p : dep M≤318
  · obtain ⟨a,b,c,t,e,w⟩ := (limit h p).only
    have := three8 h a b
    omega
  omega

theorem size8 (h : Double M) : 274≤M.length := by
  have := sections (d:=7) (m:=146) (fun _ g => Wigeon.lower7 g) h
  have := eight M h
  omega

theorem nine : Depth 9 818 := by
  intro L h
  have g : 3*9*319 ≤ sumCuts dep L :=
    cut_ge h (fun _ f => (ticks eight f).2)
  have := variance h
  have := moment_floor h
  have := ticks Sandpiper.nine h
  omega

theorem size9 {N : List (Box 9)} (h : Double N) : 514≤N.length := by
  have := sections (d:=8) (m:=274) (fun _ g => size8 g) h
  have := nine N h
  omega

end Ternary.Tanager
