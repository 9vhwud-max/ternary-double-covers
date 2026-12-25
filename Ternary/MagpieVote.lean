import Ternary.MagpieDegree

/-! A weight-three edge cannot receive two choices. -/
namespace Ternary.Magpie
open Lower Chart
set_option maxHeartbeats 930000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

def low (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (i : Fin d) :=
  if i=s then 0 else tri (Xij L i (f i))

theorem low_total (H : Hub L s o) (F : Routing L s f) :
    2*sumI (low L s f)≤mass L tri := by
  let b (i j : Fin d) := pick s f i j*tri (Xij L i j)
  have a (i) : sumI (b i)=low L s f i := by
    by_cases z : i=s
    · simp [b,pick,z,low,sumI_zero]
    have h (j) : b i j=tri (Xij L i (f i))*(if j=f i then 1 else 0) := by
      by_cases e : j=f i <;> simp [b,pick,z,e]
    rw [funext h,sumI_mul,sumI_delta,Nat.mul_one,low,ite_eq_right z]
  have g (i j) : b i j+b j i≤tri (Xij L i j) := by
    have r := (vote_price H F i j).2.2
    unfold b tri; rw [Xij_symm L j i,←Nat.add_mul]
    unfold votes at r; split <;> omega
  have z : plane b + plane (fun i j => b j i)≤mass L tri := by
    rw [← plane_sum]; exact sumI_mono fun i => sumI_mono (g i)
  have y : plane (fun i j => b j i)=plane b := (Sora.transpose b).symm
  have k : plane b=sumI (low L s f) := congrArg sumI (funext a)
  rw [y,k] at z; omega

theorem vote_mass (H : Hub L s o) (F : Routing L s f) :
    2*(d-1)+mass L tri ≤ 2*mass L heavy := by
  have g (i j) : votes s f i j+tri (Xij L i j)≤2*heavy (Xij L i j) := by
    have := vote_price H F i j
    unfold tri heavy; split <;> split <;> omega
  have t := sumI_mono fun i => sumI_mono (g i)
  simp only [sumI_add,sumI_mul] at t
  change plane (votes s f)+mass L tri≤2*mass L heavy at t
  rw [vote_total] at t; exact t

theorem mass_floor (L : List (Box d)) :
    mass L unit+2*mass L two+4*mass L heavy≤2*C L 2+mass L tri ∧
    (mass L large=0 → mass L unit+2*mass L two+4*mass L heavy=2*C L 2+mass L tri) := by
  let p (x : Nat) := unit x+2*two x+4*heavy x
  have h (x) : p x≤x+tri x := by unfold p unit two heavy tri; grind
  have t := sumI_mono fun i => sumI_mono fun j => h (Xij L i j)
  simp only [p,sumI_add,sumI_mul,sum_Xij] at t
  refine ⟨t,?_⟩
  intro z; apply Nat.le_antisymm t
  have g (i j) : Xij L i j + tri (Xij L i j) ≤ p (Xij L i j) := by
    have u : large (Xij L i j)≤degree L large i :=
      sumI_ge (fun j => large (Xij L i j)) j
    have w := half L (w₀:=large) rfl i
    have e : Xij L i j<5 := by
      change (if 5≤Xij L i j then 1 else 0)≤_ at u
      split at u <;> omega
    unfold p unit two heavy tri
    grind
  have l := sumI_mono fun i => sumI_mono (g i)
  simp only [p,sumI_add,sumI_mul,sum_Xij] at l
  exact l

end Ternary.Magpie
