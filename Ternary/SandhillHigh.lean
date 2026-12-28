import Ternary.SandhillBounds

/-! Move the starred zero rule with the ordering of the four named axes. -/
namespace Ternary.Sandhill
open Lower Chart
set_option maxHeartbeats 2980000
set_option maxRecDepth 4096

open Poliolimnas Greylag Leafbird Stonechat Antwren Rosella
variable {p : Trogon.Quad → Nat} {A B C D : Fin 4}

theorem transport (h : Trogon.Rules p) (v : [A,B,C,D].Nodup) :
    Trogon.High (grid p A B C D) := by
  intro a b c d s z
  let X : Trogon.Quad := [(A,a),(B,b),(C,c),(D,d)]
  have st : Trogon.Starred X := by
    rcases s with rfl|rfl|rfl|rfl
    · exact ⟨A,by simp [X]⟩
    · exact ⟨B,by simp [X]⟩
    · exact ⟨C,by simp [X]⟩
    exact ⟨D,by simp [X]⟩
  obtain ⟨i,hi,y⟩ := h.high (show Valid X from v) rfl st z
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at v
  simp only [X,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hi
  rcases hi with ⟨e,t⟩|⟨e,t⟩|⟨e,t⟩|⟨e,t⟩
  · subst i;subst a
    have nB : B≠A := by grind
    have nC : C≠A := by grind
    have nD : D≠A := by grind
    refine .inl ⟨rfl,fun k => ?_⟩
    simpa [X,grid,Trogon.replaceStar,nB,nC,nD] using y k
  · subst i;subst b
    have nA : A≠B := by grind
    have nC : C≠B := by grind
    have nD : D≠B := by grind
    refine .inr (.inl ⟨rfl,fun k => ?_⟩)
    simpa [X,grid,Trogon.replaceStar,nA,nC,nD] using y k
  · subst i;subst c
    have nA : A≠C := by grind
    have nB : B≠C := by grind
    have nD : D≠C := by grind
    refine .inr (.inr (.inl ⟨rfl,fun k => ?_⟩))
    simpa [X,grid,Trogon.replaceStar,nA,nB,nD] using y k
  · subst i;subst d
    have nA : A≠D := by grind
    have nB : B≠D := by grind
    have nC : C≠D := by grind
    refine .inr (.inr (.inr (⟨rfl,fun k => ?_⟩)))
    simpa [X,grid,Trogon.replaceStar,nA,nB,nC] using y k

end Ternary.Sandhill
