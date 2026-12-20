import Ternary.ContactGainSpread
namespace Ternary.Active.Refine.Foot.Offset.Toll.Contact
open Chart Lower Corner Cascade
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

private theorem two_points {y : Window d} (ne : x ≠ y) (g : Window d → Nat) :
    g x + g y ≤ census 1 1 g := by
  let P (v) := if v=x then g v else 0
  let Q (v) := if v=x then 0 else g v
  have b (v) : P v + Q v = g v := by unfold P Q; split <;> omega
  have e := congrArg (census 1 1) (funext b)
  rw [census_add] at e
  rw [←e]
  simpa [P,Q,Ne.symm ne] using Nat.add_le_add (point_lower P x) (point_lower Q y)


private theorem pure_pay (w : Five L) (p : pure L i x) : 0 < actual L i x := by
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
        have m := pure_receipts w p
        rcases t with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] at r <;> omega


noncomputable def rebate (L : List (Box d)) (x : Window d) :=
  multiple L x + single L x + emptyAt L x * late L x

theorem twelve (h : Double L) (w : Five L) (s : Island L K a i)
    (noneUsed : subtotal K (rebate L) = 0) : 12 ≤ subtotal K (spare L) := by
  apply Nat.le_of_not_lt; intro small
  by_cases clean : Clean L K
  · have := clean_twenty h w s clean; omega
  obtain ⟨x,n,z,b⟩ : ∃ x, K x ≠ 0 ∧ count L x=0 ∧ 10 ≤ spare L x := by
    apply Classical.byContradiction; intro no
    exact clean (fun y k g => Nat.lt_of_not_ge (fun p => no ⟨_,k,g,p⟩))
  have no (y) (k : K y ≠ 0) :
      multiple L y=0 ∧ single L y=0 ∧ emptyAt L y * late L y=0 := by
    have m := point_lower (fun y => K y * rebate L y) y
    change K y * rebate L y ≤ subtotal K (rebate L) at m
    rw [noneUsed,show K y=1 by have := s.binary y; omega,Nat.one_mul,rebate] at m; omega
  obtain ⟨j,g⟩ := live_at h z
  have one : crowd L x=1 := by
    have m := (no x n).1
    have := crowd_size w g
    unfold multiple at m; split at m <;> grind
  have t : Exception L K x j := by
    refine ⟨n,z,g,one,?_⟩
    intro y l k q r ne
    have m := two_points ne (fun v => K v * spare L v)
    rw [show K x=1 by have := s.binary x; omega,
      show K y=1 by have := s.binary y; omega,Nat.one_mul,Nat.one_mul] at m
    unfold subtotal at small
    obtain ⟨p,a⟩ := pure_of_small q r (by omega)
    exact ⟨p,by omega⟩
  have st := strain h w s t (fun y k => (no y k).2.1)
  have early : ¬Late L x := by
    intro e
    have m := (no x n).2.2
    simp [emptyAt,z,late,e] at m
  have p := pure_of_early h w st early
  have pay := pure_pay w p
  have e := sumI_ge (fun l => pureBill L l x) j
  rw [show pureBill L j x = actual L j x from ite_eq_left p] at e
  have c := account L x
  rw [spent,show emptyAt L x = 1 from ite_eq_left z] at c; omega

theorem island_gain (h : Double L) (w : Five L) (s : Island L K a i) :
    4 * subtotal K (emptyAt L) ≤ 91*subtotal K (spare L) + 170*subtotal K (rebate L) := by
  by_cases large : 20 ≤ subtotal K (spare L)
  · have := broad h w s; omega
  have := local_min h w s
  have := low w s (by omega)
  have := defect h w s
  by_cases no : subtotal K (rebate L) = 0
  · have := twelve h w s no; omega
  by_cases t : subtotal K (spare L) = 10 <;> omega

end Ternary.Active.Refine.Foot.Offset.Toll.Contact
