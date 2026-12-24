import Ternary.HazelSuspension

/-! In the suspension, none of the new triples can be a loose exception. -/
namespace Ternary.Hazel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

theorem old_mem {R : List (Box d)} (x : Box d) {y : Box d} (hy : y ∈ R) :
    atop (.one 0) y ∈ rise x R := by
  apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
  exact List.mem_flatMap.mpr ⟨y,hy,List.mem_cons_self⟩

theorem old_axis {i : Fin (d+1)} (r : i ≠ 0) (x : Box d) :
    wide (atop (.one 0) x) i = wide (atop (.omitOne 0) x) i := by
  cases i using Fin.cases with
  | zero => contradiction
  | succ i => rfl

variable {a b c : Fin (d+1)} {x y : Box d} {R : List (Box d)}

theorem no_old_pair (hx : Xij (rise x R) a b = 0) (ne : a ≠ b)
    (hy : y ∈ R) (h : pairs y = 2)
    (qa : wide (atop (.omitOne 0) y) a = 1) (qb : wide (atop (.omitOne 0) y) b = 1) :
    a = 0 ∨ b = 0 := by
  by_cases u : a = 0
  · exact .inl u
  by_cases v : b = 0
  · exact .inr v
  have t := term (old_mem x hy) (pair a b)
  rw [pair_total _ ne,hx,pair,atop_one,h,old_axis u,old_axis v,qa,qb] at t
  contradiction

theorem no_new_cube (U : Loose (rise x R) a b c) (hy : y ∈ R) :
    cube a b c (atop (.omitOne 0) y) = 0 := by
  by_cases z : cube a b c (atop (.omitOne 0) y) = 0
  · exact z
  have h : pairs y = 2 := by
    unfold cube at z
    rw [atop_pair] at z
    split at z <;> omega
  have qa := cube_first z
  have qb := cube_second z
  have qc := cube_third z
  have := no_old_pair U.a U.ij hy h qa qb
  have := no_old_pair U.b U.ik hy h qa qc
  have := no_old_pair U.c U.jk hy h qb qc
  have := U.ij
  have := U.ik
  have := U.jk
  grind

theorem old_cubes (hx : pairs x = 0) (U : Loose (rise x R) a b c) :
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
  rw [no_new_cube U hy,Nat.add_zero]

theorem old_cost (R : List (Box d)) (hx : pairs x = 0) :
    5*sumT (extra (rise x R)) ≤ 6*C R 3 := by
  let B := R.map (atop (.one 0))
  have t (i j k) : 5*extra (rise x R) i j k ≤ size3 B i j k := by
    by_cases z : Five (rise x R) i j k
    · have q := extra_cost (rise x R) i j k
      unfold size3 at q ⊢
      rw [old_cubes hx z.1] at q
      exact q
    simp [extra,z]
  have u := monoT (F:=fun i j k => 5*extra (rise x R) i j k) (G:=size3 B) t
  have e : C B 3 = C R 3 := by
    simp [C,B,total,Function.comp_def,atop_one]
    rfl
  rwa [mulT,size_total,e] at u

end Ternary.Hazel
