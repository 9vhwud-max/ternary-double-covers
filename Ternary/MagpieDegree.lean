import Ternary.MagpieRows

/-! Even incidence counts and the location of all weight-one edges. -/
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

variable {w₀ : Nat → Nat}

theorem mass_even (L : List (Box d)) (z : w₀ 0=0) : mass L w₀%2=0 :=
  even_degree (fun i j => w₀ (Xij L i j))
    (fun i j => by rw [Xij_symm]) (fun i => by simp [Xij,z])

theorem half (L : List (Box d)) (z : w₀ 0=0) (i : Fin d) :
    2*degree L w₀ i≤mass L w₀ := by
  have t (j : Fin d) : w₀ (Xij L i j)≤if j=i then 0 else degree L w₀ j := by
    by_cases e : j=i
    · simp [e,Xij,z]
    rw [ite_eq_right e,Xij_symm]
    exact sumI_ge (fun k => w₀ (Xij L j k)) i
  have p : degree L w₀ i≤sumI (fun j => if j=i then 0 else degree L w₀ j) := sumI_mono t
  have := without (degree L w₀) i
  unfold mass; omega

theorem half_five (L : List (Box d)) (i : Fin d) :
    2*degree L five i ≤ mass L large := by
  have h : degree L five i ≤ degree L large i := by
    apply sumI_mono; intro j
    unfold five large; split <;> split <;> omega
  have := half L (w₀:=large) rfl i
  omega

theorem split_high (L : List (Box d)) (i : Fin d) :
    degree L high i=degree L four i+degree L five i := by
  have h (p : Nat) : high p=four p+five p := by
    unfold high four five; grind
  simp only [degree,h,sumI_add]

theorem split_heavy (L : List (Box d)) (i : Fin d) :
    degree L heavy i=degree L tri i+degree L high i := by
  have h (p : Nat) : heavy p=tri p+high p := by
    unfold heavy tri high; split <;> split <;> split <;> omega
  simp only [degree,h,sumI_add]

theorem split_present (L : List (Box d)) (i : Fin d) :
    degree L present i=degree L unit i+degree L two i+degree L heavy i := by
  have h (p : Nat) : present p=unit p+two p+heavy p := by
    unfold present unit two heavy; grind
  simp only [degree,h,sumI_add]

theorem unit_count (H : Hub L s o) (a : i≠s) :
    degree L unit i=unit (Xij L i s) := by
  have h (j : Fin d) : unit (Xij L i j)=unit (Xij L i s)*(if j=s then 1 else 0) := by
    by_cases e : j=s
    · simp [e]
    have g : Xij L i j≠1 := fun h => e ((Nuthatch.unit_centre H h).resolve_left a)
    simp [unit,g,e]
  unfold degree; rw [funext h,sumI_mul,sumI_delta,Nat.mul_one]

theorem unit_mass (H : Hub L s o) : mass L unit=2*degree L unit s := by
  have g (i : Fin d) :
      degree L unit i=unit (Xij L s i)+degree L unit s*base s i := by
    by_cases a : i=s
    · subst i; simp [Xij,unit,base]
    rw [unit_count H a,Xij_symm]
    simp [base,a]
  have t := congrArg sumI (funext g)
  rw [sumI_add,sumI_mul,base_sum,Nat.mul_one] at t
  change mass L unit=degree L unit s+degree L unit s at t
  omega

theorem lines (_H : Hub L s o) (F : Routing L s f) (i : Fin d) :
    1≤degree L heavy i+base s i := by
  by_cases e : i=s
  · simp [base,e]
  have a := (F i e).heavy
  have g : heavy (Xij L i (f i)) ≤ degree L heavy i :=
    sumI_ge (fun j => heavy (Xij L i j)) (f i)
  rw [heavy,ite_eq_left a] at g; omega

end Ternary.Magpie
