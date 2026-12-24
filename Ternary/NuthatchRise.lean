import Ternary.NuthatchBound

/-! Retain only the old premium in the suspension. -/
namespace Ternary.Nuthatch
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

open Hazel
variable {x y : Box d} {R : List (Box d)} {a b c : Fin (d+1)}

theorem no_risen (D : Distinct a b c)
    (q : ¬((0=c ∧ 0<Xij (rise x R) a b) ∨ (0=a ∧ 0<Xij (rise x R) b c) ∨
      (0=b ∧ 0<Xij (rise x R) a c))) (hy : y ∈ R) :
    cube a b c (atop (.omitOne 0) y) = 0 := by
  by_cases z : cube a b c (atop (.omitOne 0) y) = 0
  · exact z
  have h : pairs y = 2 := by
    unfold cube at z; rw [atop_pair] at z; split at z <;> omega
  have qa := cube_first z
  have qb := cube_second z
  have qc := cube_third z
  have ab := D.1; have ac := D.2.1; have bc := D.2.2
  by_cases r : a = 0
  · have t : Xij (rise x R) b c=0 := by grind
    have := no_old_pair t bc hy h qb qc; grind
  by_cases t : b = 0
  · have u : Xij (rise x R) a c=0 := by grind
    have := no_old_pair u ac hy h qa qc; grind
  by_cases u : c = 0
  · have v : Xij (rise x R) a b=0 := by grind
    have := no_old_pair v ab hy h qa qb; grind
  have g := wide3 (atop (.one 0) y) ab ac bc
  rw [atop_one,old_axis r,old_axis t,old_axis u,qa,qb,qc] at g; omega

theorem old_only (hx : pairs x = 0) (D : Distinct a b c)
    (q : ¬((0=c ∧ 0<Xij (rise x R) a b) ∨ (0=a ∧ 0<Xij (rise x R) b c) ∨
      (0=b ∧ 0<Xij (rise x R) a c))) :
    Sora.count (rise x R) a b c = Sora.count (R.map (atop (.one 0))) a b c := by
  have z (v : Z) : cube a b c (atop (.omitOne v) x) = 0 := by
    simp [cube,atop_pair,hx]
  unfold Sora.count
  rw [rise,total_cons,total_cons,total_cons,z,z,z,doublet_sum]
  simp only [Nat.zero_add]
  have m (f : Box (d+1) → Nat) :
      total (R.map (atop (.one 0))) f = total R fun y => f (atop (.one 0) y) := by
    simp [total,Function.comp_def]
  rw [m]; apply same; intro y hy
  rw [no_risen D q hy,Nat.add_zero]

theorem premium_rise (R : List (Box d)) (hx : pairs x = 0) :
    sumT (premium (rise x R) 0) ≤ 6*C R 3 := by
  let B := R.map (atop (.one 0))
  have t (i j k) : premium (rise x R) 0 i j k ≤ size3 B i j k := by
    unfold premium
    split
    · omega
    next e =>
      by_cases D : Distinct i j k
      · unfold size3; rw [old_only hx D e]; exact Nat.le_refl _
      unfold Distinct at D; unfold size3; rw [ite_eq_right D]; omega
  have u := monoT (F:=premium (rise x R) 0) (G:=size3 B) t
  have e : C B 3 = C R 3 := by
    simp [C,B,total,Function.comp_def,atop_one]
    rfl
  rwa [size_total,e] at u

end Ternary.Nuthatch
