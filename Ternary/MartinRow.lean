import Ternary.MartinSplit

/-! Balance the central products against a contribution at the opposite endpoint. -/
namespace Ternary.Martin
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
def fund (L : List (Box d)) (s : Fin d) :=
  2*degree L heavy s+2+(d-8)*(degree L unit s+degree L two s)+degree L two s

theorem allocation (hd : 10≤d) (H : Hub L s o) (F : Routing L s f) (i : Fin d) :
    4*degree L heavy i+slice (credit L) i+two (Xij L s i)+2*stamp L s i+4*base s i ≤
      4+4*degree L red i+slice (due L) i+fund L s*base s i := by
  have a := (red_cap L i).1
  have b := treatment L i
  rw [credit_all]
  by_cases e : i=s
  · subst i
    have t := centre_bound a
    have p := total_degree L s
    have w := centre_balance (U:=degree L unit s) (B:=degree L two s) (D:=d-10) (by omega)
    rw [show 2+(d-10)=d-8 by omega] at w
    rw [show Xij L s s=0 by simp [Xij],show two 0=0 by decide,
      base,ite_eq_left rfl,Nat.mul_one,fund]
    have x : stamp L s s ≤ (if 0<degree L red s then 1 else 0)+
        (if 0<degree L unit s+degree L two s then 1 else 0) := by
      unfold stamp; split <;> split <;> split <;> omega
    omega
  have h := lines H F i
  rw [base,ite_eq_right e] at h
  obtain ⟨g,z⟩ := neighbour H e
  have w := blank_bound a (by omega) g z
  have x : stamp L s i = (if 0<degree L red i then 1 else 0) := by simp [stamp,e]
  rw [base,ite_eq_right e,Nat.mul_zero,x]
  omega

theorem pooled (hd : 10≤d) (H : Hub L s o) (F : Routing L s f) :
    4*mass L heavy+sumT (credit L)+2*sumI (stamp L s)+4 ≤
      4*d+4*mass L red+sumT (due L)+2*degree L heavy s+2+
      (d-8)*(degree L unit s+degree L two s) := by
  have u := sumI_mono (allocation hd H F)
  simp only [sumI_add,sumI_mul,p_one,base_sum,Nat.mul_one] at u
  change 4*mass L heavy+sumT (credit L)+degree L two s+2*sumI (stamp L s)+4≤
    4*d+4*mass L red+sumT (due L)+fund L s at u
  unfold fund at u; omega

end Ternary.Martin
