import Ternary.PittasRegister

/-! Two consecutive splits pay for a plane, using only paths carrying a star. -/
namespace Ternary.Sandhill
open Lower Chart
set_option maxHeartbeats 2980000
set_option maxRecDepth 4096

open Poliolimnas Greylag Leafbird Stonechat Antwren Rosella
variable {p : Trogon.Quad → Nat}

theorem face (h : Trogon.Rules p) (i j k l : Fin 4) (v : [i,j,k,l].Nodup)
    (F : Cut → Plate) (t : ∀ u x y, F u x y=p [(k,x),(l,y),(j,u),(i,none)])
    (m : p [(i,none)]≤6) : Pittas.Side (F none) (fun a => F (some a)) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at v
  have X (u y : Cut) : Greylag.four (fun x => F u x y)=2*p [(l,y),(j,u),(i,none)] :=
    Trogon.axis_sum h _ _ k (by simp [Valid];grind) ⟨i,by simp⟩
      (by simp [Free];grind) fun x => t u x y
  have Y (u x : Cut) : Greylag.four (F u x)=2*p [(k,x),(j,u),(i,none)] :=
    Trogon.axis_sum h _ _ l (by simp [Valid];grind) ⟨i,by simp⟩
      (by simp [Free];grind) fun y => (t u x y).trans (h.same (.swap _ _ _))
  have XY (u : Cut) :
      Greylag.four (fun x => p [(k,x),(j,u),(i,none)])=2*p [(j,u),(i,none)] :=
    h.two (by simp [Valid];grind) ⟨i,by simp⟩ (by simp [Free];grind)
  have M (u : Cut) : Leafbird.mass (F u)=4*p [(j,u),(i,none)] := by
    simp only [Leafbird.mass,Y,Rosella.four_mul,XY]
    omega
  have R (u : Cut) : rate (F u)=p [(j,u),(i,none)] := by
    rw [rate,M];omega
  have V (u : Cut) : Leafbird.Rules (F u) := by
    refine ⟨fun x => ?_,fun y => ?_,by rw [M,R]⟩
    · rw [Y];omega
    change Greylag.four (fun x => F u x y)%2=0
    rw [X];omega
  refine ⟨V none,fun a => V (some a),?_⟩
  change Greylag.four (fun u => rate (F u))≤12
  have r : Greylag.four (fun u => p [(j,u),(i,none)])=2*p [(i,none)] :=
    h.two (by simp [Valid]) ⟨i,by simp⟩ (by simp [Free];grind)
  simp only [R,r];omega

end Ternary.Sandhill
