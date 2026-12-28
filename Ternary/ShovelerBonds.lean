import Ternary.ShovelerTransport

/-! Moving pure probes and pricing a mixed column. -/
namespace Ternary.Shoveler
open Lower Chart
set_option maxHeartbeats 2630000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
theorem rolled_width (B : List (Box (d+2))) : width B ≤ width (rolled B) := by
  apply num_mono
  rintro y ⟨b,hb,p,z⟩
  obtain ⟨t,i,g⟩ := Greenshank.pure_tail p
  refine ⟨roll b,List.mem_map.mpr ⟨b,hb,rfl⟩,?_,z⟩
  change AllPair (sn b.2.2 b.2.1)
  rw [g]
  exact sn_pair t i

theorem back_roll (h : Bonds (rolled B) (rolled P) T) : Bonds B P T := by
  have f := h.full
  have x := h.one
  have y := h.two
  have z := h.wide
  have w := rolled_width B
  simp only [rolled,live,List.length_map] at f x y z w ⊢
  exact ⟨f,x,y,by omega⟩

theorem width_step (L : Letters B P T) (S : Residual B P) (z : branch none B≠[]) :
    2^(d+2)+width B ≤ B.length+P.length+2 := by
  have liveStar : live (branch none B)=1 := by simp [live,z]
  have pay : 2^(d+1)+1 ≤ (branch none B).length+(branch none P).length+num (common B) := by
    by_cases a : num (common B)=0
    · have p := S.full a;omega
    by_cases b : num (common B)≤1
    · have p := S.one b;omega
    by_cases c : num (common B)≤2
    · have p := S.two c;omega
    have p := S.wide;omega
  have a := (L 0).wide
  have b := (L 1).wide
  have c := (L 2).wide
  have v := spread B
  have k := cut_cost B P
  simp only [Greylag.four,q] at k
  rw [Nat.pow_succ]
  omega

end Ternary.Shoveler
