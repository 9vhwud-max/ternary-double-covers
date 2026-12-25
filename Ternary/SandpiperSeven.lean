import Ternary.SandpiperIntegrality

/-! Seven-dimensional depth is at least 104. -/
namespace Ternary.Sandpiper
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

theorem exact7 {L : List (Box 7)} (h : Double L) :
    321*C L 0+258*C L 1+196*C L 2+136*C L 3+80*C L 4+32*C L 5=4374+64*dep L := by
  have z : ∀ j : Fin 8, curve 7 j.val=wide 321 258 196 136 80 32 0 j.val := by decide +kernel
  have e : (fun b : Box 7 => curve 7 (pairs b))=
      fun b => wide 321 258 196 136 80 32 0 (pairs b) := by
    funext b; exact z ⟨pairs b,Nat.lt_succ_of_le (pairs_le b)⟩
  have t := depth_total h (by have := depth7 L h; omega) (by decide +kernel)
  rw [e] at t
  simp only [wide,tariff,total_plus,total_scale,Nat.zero_mul,Nat.add_zero] at t
  exact t

theorem at7 : Depth 7 104 := by
  intro L h
  have w := ticks depth7 h
  have g := exact7 h
  have a := wide_quote (a:=357) (b:=330) (c:=252) (t:=152) (e:=64) (u:=0) (v:=0)
    (m:=10374) h P.lift rfl (by decide +kernel)
  have b := wide_quote (a:=903) (b:=846) (c:=732) (t:=568) (e:=368) (u:=160) (v:=0)
    (m:=46074) h D.lift rfl (by decide +kernel)
  have c := wide_quote (a:=8001) (b:=7362) (c:=5764) (t:=3720) (e:=1872) (u:=480) (v:=0)
    (m:=280182) h high.lift rfl (by decide +kernel)
  have n := near h
  have r := seven_price h
  have p := Hazel.pair_price (by decide) h
  have v := Hazel.base_price h
  by_cases q : dep L=103
  · exact False.elim (conflict (a:=C L 0) (b:=C L 1) (c:=C L 2) (t:=C L 3)
      (e:=C L 4) (u:=C L 5) (by omega) (by omega) (by omega) n r (by omega) (by omega) (by omega))
  omega

def better7 := from_depth at7

end Ternary.Sandpiper
