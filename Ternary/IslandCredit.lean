import Ternary.MaxPrice
import Ternary.RelaxPrice

/-! Pure bills have a local divisibility law. Unless some hole has
no pure line, the cost on an island is exactly 60 times its deficit. -/
namespace Ternary.Active.Refine.Foot.Offset.Toll
open Chart Lower Corner Cascade
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j : Fin d}

noncomputable def spent (L : List (Box d)) (x : Window d) :=
  sumI (fun i => pureBill L i x)

noncomputable def spare (L : List (Box d)) (x : Window d) :=
  10 * emptyAt L x - spent L x

theorem account (L : List (Box d)) (x : Window d) :
    spare L x + spent L x = 10 * emptyAt L x := by
  have b (i : Fin d) : pureBill L i x ≤ 10 * flag L i x := by
    by_cases p : pure L i x
    · simp [pureBill,p,flag,p.1,actual]; omega
    simp [pureBill,p]
  have t := sumI_mono b
  rw [sumI_mul] at t
  exact Nat.sub_add_cancel (Nat.le_trans t (Nat.mul_le_mul_left _ (flag_sum L x)))

theorem balance (L : List (Box d)) (K : Window d → Nat) :
    subtotal K (spare L) + subtotal K (spent L) = 10 * subtotal K (emptyAt L) := by
  simp only [subtotal,←census_add,←Nat.mul_add,account,Nat.mul_left_comm _ 10,census_mul]

theorem total_spare (L : List (Box d)) : census 1 1 (spare L) = unused L := by
  have e := congrArg (census 1 1) (funext (account L))
  rw [census_add,census_mul] at e
  unfold unused holes pureCost
  unfold spent at e; omega

theorem pure_of_small (z : count L x = 0) (s : serves L i x) (b : spare L x < 10) :
    pure L i x ∧ actual L i x + spare L x = 10 := by
  have no (k) (n : k ≠ i) : ¬pure L k x := fun e => n (e.2.2 i s.1.1).symm
  have eq (k) : pureBill L k x = pureBill L i x*(if k=i then 1 else 0) := by
    by_cases e : k=i
    · simp [e]
    simp [pureBill,e,no k e]
  have e := account L x
  rw [spent,funext eq,sumI_mul,sumI_delta,Nat.mul_one,show emptyAt L x = 1 by simp [emptyAt,z]] at e
  unfold pureBill at e
  split at e
  · next p => exact ⟨p,by omega⟩
  omega

theorem pure_receipts (w : Five L) (p : pure L i x) :
    actual L i x + sum3 (fun v => pay L i (put x i (some v))) = 60 := by
  obtain ⟨a,b,c,f,h,_,hb,hc,hf,_,t⟩ := p.1.2.2.2.2
  have e : put x i none = x := by rw [←p.2.1,put_back]
  dsimp only at hb hc hf t
  have z := p.1.2.1
  cases b with
  | none => rw [e] at hb; omega
  | some b =>
    cases c with
    | none => rw [e] at hc; omega
    | some c =>
      cases f with
      | none => rw [e] at hf; omega
      | some f =>
        have tr : Triple b c f := by
          simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,Option.some.injEq] at h
          unfold Triple; grind
        have r := reorder tr (fun u => pay L i (put x i u))
        simp only [sum4,(Refine.weight w (keep p.1.1 (some b))).1,
          (Refine.weight w (keep p.1.1 (some c))).1,(Refine.weight w (keep p.1.1 (some f))).1] at r
        unfold actual
        rcases t with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] at r <;> omega

private theorem exact_line (w : Five L) (p : pure L i (put x i none)) :
    allAt i (fun y => emptyAt L y * pay L i y) x =
      allAt i (fun y => occupied L y * pay L i y + pureBill L i y) x := by
  have b := pure_receipts w p
  have z := p.1.2.1
  have hp (u : Fin 3) : count L (put x i (some u)) = 2 := by
    simpa only [put_twice] using pos_of_pure p u
  have no (u : Fin 3) : ¬pure L i (put x i (some u)) := by
    intro s; have := s.1.2.1; rw [hp] at this; contradiction
  have f : pay L i (put x i none) = 60 := by rw [(Refine.weight w p.1.1).1,p.1.2.2.1]
  simp [allAt,sum4,sum3,occupied,emptyAt,z,hp,pureBill,p,no,f]
  simp only [sum3,put_twice] at b; omega

theorem exact_island (w : Five L) (s : Island L K a i)
    (small : subtotal K (spare L) < 10) :
    60 * subtotal K (emptyAt L) = 60 * subtotal K (occupied L) + subtotal K (spent L) := by
  let A (j : Fin d) (x) := K x * (emptyAt L x * pay L j x)
  let B (j : Fin d) (x) := K x * (occupied L x * pay L j x + pureBill L j x)
  have row (j : Fin d) (x) : allAt j (A j) x = allAt j (B j) x := by
    by_cases act : serves L j x ∧ K x ≠ 0
    · obtain ⟨g,n⟩ := act
      obtain ⟨u,z⟩ := g.2
      have l := point_lower (fun y => K y * spare L y) (put x j u)
      rw [s.closed x j g u,show K x=1 by have := s.binary x; omega,Nat.one_mul] at l
      have p := (pure_of_small z (keep g u) (Nat.lt_of_le_of_lt l small)).1
      have e : u=none := (axis_put_self x j u).symm.trans p.2.1
      subst u
      simpa only [A,B,allAt,sum4,sum3,s.closed x j g,Nat.mul_add] using
        congrArg (fun n => K x * n) (exact_line w p)
    have off (u) : A j (put x j u) = B j (put x j u) := by
      by_cases g : serves L j (put x j u)
      · have y : serves L j x := by simpa only [put_twice,put_back] using keep g (axis x j)
        have m : K x=0 := Classical.byContradiction fun e => act ⟨y,e⟩
        simp [A,B,s.closed x j y,m]
      simp [A,B,pay,vote,g,pureBill,show ¬pure L j (put x j u) from fun t => g t.1.1]
    simp only [allAt,sum4,sum3,off]
  have e (j) : census 1 1 (A j) = census 1 1 (B j) := by
    have m := congrArg (census 1 1) (funext (row j))
    rw [average,average] at m; omega
  have all := congrArg sumI (funext e)
  rw [←census_sumI 1 1 A,←census_sumI 1 1 B] at all
  have vis (x) (k : K x ≠ 0) : sumI (fun j => pay L j x) = 60 := by
    have y : ∃ j, serves L j x := by
      cases s.connected x k with
      | here => exact ⟨i,s.direction⟩
      | step _ h v => exact ⟨_,keep h v⟩
    simpa [reserve,y] using pooled w x
  have m (x) : sumI (fun j => A j x) = 60*(K x*emptyAt L x) := by
    by_cases k : K x = 0
    · simp [A,k,sumI_zero]
    simp only [A,sumI_mul,vis x k]; ac_rfl
  have n (x) : sumI (fun j => B j x) = 60*(K x*occupied L x) + K x*spent L x := by
    by_cases k : K x = 0
    · simp [B,k,sumI_zero]
    simp only [B,sumI_mul,sumI_add,vis x k,Nat.mul_add,spent]
    congr 1; ac_rfl
  rw [funext m,funext n,census_add,census_mul,census_mul] at all
  exact all

end Ternary.Active.Refine.Foot.Offset.Toll
