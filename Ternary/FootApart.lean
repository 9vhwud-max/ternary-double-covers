import Ternary.FootFinite

/-! Along any triangle of a trial the two boxes meeting a positive
window have distinct sides. We count both ordered orientations. -/
namespace Ternary.Active.Refine.Foot
open Chart Lower SupportCode
variable {d : Nat}

theorem same_side {x : Window d} {b c : Box d} {i : Fin d}
    (hb : oddHit x b = 1) (hc : oddHit x c = 1) (e : axis b i = axis c i)
    (u : Cut) : oddHit (put x i u) b = oddHit (put x i u) c := by
  obtain ⟨m,hm⟩ := factor x b i
  obtain ⟨n,hn⟩ := factor x c i
  have p := hm (axis x i)
  have q := hn (axis x i)
  rw [put_back] at p q
  unfold oddHit at *
  rw [p,Nat.mul_mod] at hb
  rw [q,Nat.mul_mod] at hc
  have a : m % 2 = 1 := by
    by_cases z : m % 2 = 0
    · rw [z,Nat.mul_zero] at hb; contradiction
    omega
  have b' : n % 2 = 1 := by
    by_cases z : n % 2 = 0
    · rw [z,Nat.mul_zero] at hc; contradiction
    omega
  rw [hm,hn,e,Nat.mul_mod,Nat.mul_mod _ n,a,b']

theorem remove_hits (B : List (Box d)) (b : Box d) (x : Window d) (i : Fin d)
    (hb : oddHit x b = 1)
    (s : ∀ c ∈ B, oddHit x c = 1 → axis b i = axis c i) :
    ∃ R : List (Box d), ∀ u, count B (put x i u) =
      count B x * oddHit (put x i u) b + count R (put x i u) := by
  induction B with
  | nil => exact ⟨[],by simp [count]⟩
  | cons c l ih =>
    obtain ⟨R,f⟩ := ih (fun z m => s z (List.mem_cons_of_mem _ m))
    by_cases h : oddHit x c = 1
    · refine ⟨R,fun u => ?_⟩
      have g := same_side hb h (s c List.mem_cons_self h) u
      change oddHit _ c + count l _ = (oddHit x c + count l x) * _ + _
      rw [h,f u,←g,Nat.add_mul,Nat.one_mul]; omega
    refine ⟨c::R,fun u => ?_⟩
    have z : oddHit x c = 0 := by unfold oddHit at *; omega
    change oddHit _ c + count l _ = (oddHit x c + count l x) * _ + (oddHit _ c + count R _)
    rw [z,f u,Nat.zero_add]; omega

theorem positive_pair {B : List (Box 5)} {J : Window 5 → Nat}
    (t : Trial B J) (x : Window 5) (i : Fin 5) (a : Triangle B J x i) (p : count B x = 2)
    (b : Box 5) (hb : oddHit x b = 1) :
    ∃ c ∈ B, oddHit x c = 1 ∧ axis b i ≠ axis c i := by
  apply Classical.byContradiction
  intro no
  have same (c) (m : c ∈ B) (hc : oddHit x c = 1) : axis b i = axis c i :=
    Classical.byContradiction (fun ne => no ⟨c,m,hc,ne⟩)
  obtain ⟨R,f⟩ := remove_hits B b x i hb same
  have e := Corner.odd_parity x b i
  have lo : 1 ≤ allAt i (fun v => oddHit v b) x := by
    obtain ⟨_,_,_,_,_,r⟩ := arrange (fun _ => 0) (axis x i)
    rw [allAt,←r,put_back]; omega
  have sum : 2 * allAt i (fun v => oddHit v b) x + allAt i (count R) x = 6 := by
    have z := a.2
    simp only [allAt,sum4,sum3,f,p] at z ⊢
    omega
  have small : allAt i (count R) x = 2 := by omega
  have nil (v) : count R (put x i v) = 0 := by
    have h := doubled R i x v
    have g := t.mass _ (a.1 v)
    rw [f,p] at g
    omega
  simp [allAt,sum4,sum3,nil] at small

theorem separates {B : List (Box 5)} {J : Window 5 → Nat} (t : Trial B J)
    (x : Window 5) (i : Fin 5) (a : Triangle B J x i) (p : count B x = 2) :
    2 ≤ total B (fun b => total B (fun c =>
      (oddHit x b * oddHit x c) * (if axis b i = axis c i then 0 else 1))) := by
  rw [←p]
  apply total_le
  intro b _
  by_cases hit : oddHit x b = 1
  · obtain ⟨c,m,hc,ne⟩ := positive_pair t x i a p b hit
    obtain ⟨l,r,eq⟩ := List.append_of_mem m
    rw [eq]
    simp only [total,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
      hit,hc,ite_eq_right ne,Nat.one_mul]
    omega
  have z : oddHit x b = 0 := by unfold oddHit at *; omega
  rw [z]
  exact Nat.zero_le _

end Ternary.Active.Refine.Foot
