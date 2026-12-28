import Ternary.SandhillFace

/-! Name the four axes in any order and check each of the twelve plane budgets. -/
namespace Ternary.Sandhill
open Lower Chart
set_option maxHeartbeats 2980000
set_option maxRecDepth 4096

open Poliolimnas Greylag Leafbird Stonechat Antwren Rosella
def grid (p : Trogon.Quad → Nat) (A B C D : Fin 4) : Table :=
  fun a b c d => p [(A,a),(B,b),(C,c),(D,d)]

variable {p : Trogon.Quad → Nat} {A B C D : Fin 4}

theorem bounds (h : Trogon.Rules p) (v : [A,B,C,D].Nodup)
    (m : ∀ i, p [(i,none)]≤6) : Pittas.Bounds (grid p A B C D) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at v
  constructor
  · exact face h A B C D (by simp; grind)
      (fun u x y => grid p A B C D none u x y)
      (fun _ _ _ => h.same (.trans (.cons _ (.swap _ _ _)) (.trans (.swap _ _ _)
        (.trans (.cons _ (.cons _ (.swap _ _ _))) (.trans (.cons _ (.swap _ _ _)) (.cons _ (.cons _ (.swap _ _ _)))))))) (m A)
  · exact face h A C B D (by simp; grind)
      (fun u x y => grid p A B C D none x u y)
      (fun _ _ _ => h.same (.trans (.swap _ _ _) (.trans (.cons _ (.cons _ (.swap _ _ _)))
        (.trans (.cons _ (.swap _ _ _)) (.cons _ (.cons _ (.swap _ _ _))))))) (m A)
  · exact face h A D B C (by simp; grind)
      (fun u x y => grid p A B C D none x y u)
      (fun _ _ _ => h.same (.trans (.swap _ _ _) (.trans (.cons _ (.swap _ _ _)) (.cons _ (.cons _ (.swap _ _ _)))))) (m A)
  · exact face h B A C D (by simp; grind)
      (fun u x y => grid p A B C D u none x y)
      (fun _ _ _ => h.same (.trans (.cons _ (.swap _ _ _)) (.trans (.swap _ _ _)
        (.trans (.cons _ (.cons _ (.swap _ _ _))) (.cons _ (.swap _ _ _)))))) (m B)
  · exact face h B C A D (by simp; grind)
      (fun u x y => grid p A B C D x none u y)
      (fun _ _ _ => h.same (.trans (.cons _ (.cons _ (.swap _ _ _)))
        (.trans (.cons _ (.swap _ _ _)) (.cons _ (.cons _ (.swap _ _ _)))))) (m B)
  · exact face h B D A C (by simp; grind)
      (fun u x y => grid p A B C D x none y u)
      (fun _ _ _ => h.same (.trans (.cons _ (.swap _ _ _)) (.cons _ (.cons _ (.swap _ _ _))))) (m B)
  · exact face h C A B D (by simp; grind)
      (fun u x y => grid p A B C D u x none y)
      (fun _ _ _ => h.same (.trans (.swap _ _ _) (.trans (.cons _ (.cons _ (.swap _ _ _))) (.cons _ (.swap _ _ _))))) (m C)
  · exact face h C B A D (by simp; grind)
      (fun u x y => grid p A B C D x u none y)
      (fun _ _ _ => h.same (.trans (.cons _ (.cons _ (.swap _ _ _))) (.cons _ (.swap _ _ _)))) (m C)
  · exact face h C D A B (by simp; grind)
      (fun u x y => grid p A B C D x y none u)
      (fun _ _ _ => h.same (.cons _ (.cons _ (.swap _ _ _)))) (m C)
  · exact face h D A B C (by simp; grind)
      (fun u x y => grid p A B C D u x y none)
      (fun _ _ _ => h.same (.trans (.swap _ _ _) (.cons _ (.swap _ _ _)))) (m D)
  · exact face h D B A C (by simp; grind)
      (fun u x y => grid p A B C D x u y none)
      (fun _ _ _ => h.same (.cons _ (.swap _ _ _))) (m D)
  · exact face h D C A B (by simp; grind)
      (fun u x y => grid p A B C D x y u none)
      (fun _ _ _ => rfl) (m D)

end Ternary.Sandhill
