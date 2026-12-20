import Ternary.FootTrial
import Ternary.FootSize

/-! Tests on the projected list. Outside the chosen mask we impose
no exact-cover hypothesis, not even that all counts are even. -/
namespace Ternary.Active.Refine.Foot
open Chart Lower SupportCode
variable {d : Nat} {L : List (Box d)} {B : List (Box 5)} {J : Window 5 → Nat}

private theorem repeat_hit (L : List (Box d)) (n : ¬L.Nodup) :
    ∃ b ∈ L, ∃ R : List (Box d), ∀ v, count L v = 2*oddHit v b + count R v := by
  induction L with
  | nil => simp at n
  | cons b t ih =>
    by_cases m : b ∈ t
    · obtain ⟨l,r,rfl⟩ := List.append_of_mem m
      refine ⟨b,by simp,l++r,fun v => ?_⟩
      simp only [count,total,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
      omega
    have := mt List.nodup_cons.mpr n
    obtain ⟨a,e,R,u⟩ := ih (fun y => this ⟨m,y⟩)
    refine ⟨a,List.mem_cons_of_mem _ e,b::R,fun v => ?_⟩
    change oddHit v b + count t v = 2*oddHit v a + (oddHit v b + count R v)
    rw [u]; omega

theorem doubled (R : List (Box d)) (i : Fin d) (x : Window d) (u : Cut) :
    2*count R (put x i u) ≤ allAt i (count R) x := by
  simp only [count,allAt,sum4,sum3,←total_plus,←total_scale]
  apply total_le
  intro b _
  have e := Corner.odd_parity x b i
  have p : oddHit (put x i u) b ≤ allAt i (fun v => oddHit v b) x := by
    obtain ⟨_,_,_,_,_,r⟩ := arrange (fun _ => 0) u
    rw [allAt,←r]; omega
  simp only [allAt,sum4,sum3] at e p
  unfold oddHit at *
  omega

/-- A repetition contributing at a triangle would leave the remaining
boxes with total two on the line but even multiplicities there. -/
theorem distinct (t : Trial B J) : B.Nodup := by
  apply Classical.byContradiction
  intro n
  obtain ⟨b,m,R,eq⟩ := repeat_hit B n
  have lo := (t.footprints b m).1
  obtain ⟨x,k,e⟩ := witness J b (by omega)
  have k1 : J x = 1 := by have := t.binary x; omega
  obtain ⟨i,p,s⟩ := t.triangles x k1
  have a := Corner.odd_parity x b i
  have u : 1 ≤ allAt i (fun v => oddHit v b) x := by
    obtain ⟨_,_,_,_,_,r⟩ := arrange (fun _ => 0) (axis x i)
    rw [allAt,←r,put_back]; omega
  have z : 2*allAt i (fun v => oddHit v b) x + allAt i (count R) x = 6 := by
    simp only [allAt,sum4,sum3,eq] at s ⊢
    omega
  have small : allAt i (count R) x = 2 := by omega
  have nil (v) : count R (put x i v) = 0 := by
    have f := doubled R i x v
    have g := t.mass _ (p v)
    rw [eq] at g
    omega
  simp [allAt,sum4,sum3,nil] at small

theorem Trial.totals (t : Trial B J) :
    subtotal J (count B) = 2*subtotal J (occupied B) ∧
    subtotal J (emptyAt B) = subtotal J (occupied B) + 1 ∧
    subtotal J (occupied B) ≤ 511 ∧ census 1 1 J ≤ 1023 := by
  have a : subtotal J (count B) = 2*subtotal J (occupied B) := by
    unfold subtotal; rw [←census_mul]
    apply congrArg (census 1 1)
    funext x
    by_cases k : J x = 0
    · simp [k]
    rcases t.mass x (by have := t.binary x; omega) with e|e <;> simp [occupied,e] <;> omega
  have b : subtotal J (emptyAt B) + subtotal J (occupied B) = census 1 1 J := by
    unfold subtotal; rw [←census_add]
    apply congrArg (census 1 1); funext x; unfold emptyAt occupied; split <;> omega
  have c := census_mono 1 1 (f:=J) (g:=fun _ => 1) t.binary
  rw [census_const] at c
  have := t.unit
  omega

theorem Trial.range (t : Trial B J) (lo : 173 ≤ census 1 1 J) :
    86 ≤ subtotal J (occupied B) ∧ 6 ≤ B.length ∧ B.length ≤ 135 ∧
      256*B.length + 78 ≤ 68*subtotal J (occupied B) := by
  have u := total_le B (area J) (fun _ => 32) (fun b m => (t.footprints b m).2)
  rw [sum_area,total_const] at u
  have := t.totals
  have := t.price
  have := t.unit
  omega

/-- Arbitrary ambient dimension; at most six axes per component. -/
theorem six_core (h : Double L) (small : L.length < 2^d)
    (w : ∀ i, sumI (component L i) ≤ 6) :
    ∃ K M, Runs L K M ∧ Deficient L K ∧ Irreducible L K ∧
      173 ≤ census 1 1 K ∧ census 1 1 K = subtotal K (count L) + 1 ∧
      (∀ x, K x = 1 → count L x = 0 ∨ count L x = 2) ∧
      (∀ x, K x = 1 → ∃ j, serves L j x ∧ Triangle L K x j) ∧
      (∀ b ∈ L, area K b = 0 ∨ 6 ≤ area K b) ∧
      ∃ b ∈ L, 11 ≤ area K b ∧ 3*area K b < weight M b := by
  obtain ⟨K,a,i,S,m⟩ := isolate h small
  obtain ⟨U,F,_,r,p,g⟩ := prune h S.binary S.closed m
  exact ⟨U,F,r,p,g,(core_size h r p).2.2,(core_law h r p g).1,
    tight h r p g (degree_bound h r w),all_triangles h r p g (degree_bound h r w),
    six_area h r p g,dense h r p g⟩

theorem finite_five (h : Double L) (w : Five L) (small : L.length < 2^d) :
    ∃ B J, Trial B J ∧ B.Nodup ∧ 173 ≤ census 1 1 J ∧ census 1 1 J ≤ 1023 ∧
      86 ≤ subtotal J (occupied B) ∧ 6 ≤ B.length ∧ B.length ≤ 135 ∧
      256*B.length + 78 ≤ 68*subtotal J (occupied B) := by
  obtain ⟨K,a,i,S,sz,_,m,_⟩ := focus_five h w small
  obtain ⟨U,F,sub,r,p,g⟩ := prune h S.binary S.closed m
  obtain ⟨B,J,t,e,_⟩ := reduce h w S sz sub r p g
  have lo : 173 ≤ census 1 1 J := by rw [e]; exact (core_size h r p).2.2
  exact ⟨B,J,t,distinct t,lo,t.totals.2.2.2,t.range lo⟩

theorem threshold (h : Double L) (w : Five L)
    (exclude : ∀ B J, B.Nodup → 6 ≤ B.length → B.length ≤ 135 →
      173 ≤ census 1 1 J → census 1 1 J ≤ 1023 → ¬Trial B J) : 2^d ≤ L.length := by
  apply Nat.le_of_not_lt; intro small
  obtain ⟨B,J,t,q,a,b,_,e,f,_⟩ := finite_five h w small
  exact exclude B J q e f a b t

end Ternary.Active.Refine.Foot
