import Ternary.HubTightNear
namespace Ternary.Active.Refine.Foot.Offset.HubTight
open Chart Lower Corner Cascade Toll Toll.Contact RG Front
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}


/-- A four-unit hole cannot occur: in the four strained patterns
the positive shares sum to 55, 52, 50, 57. -/
theorem no_four (w : Five L) (z : count L x = 0) (u : serves L i x) :
    spare L x ≠ 4 := by
  intro eq
  obtain ⟨p,ac⟩ := pure_of_small z u (by omega)
  obtain ⟨a,b,c,f,nd,_,hb,hc,hf,_,t⟩ := p.1.2.2.2.2
  have e : put x i none = x := by rw [←p.2.1,put_back]
  dsimp only at hb hc hf t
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
          simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,Option.some.injEq] at nd
          unfold Triple; grind
        have r := reorder tr (fun u => pay L i (put x i u))
        simp only [sum4,(Refine.weight w (keep p.1.1 (some b))).1,
          (Refine.weight w (keep p.1.1 (some c))).1,(Refine.weight w (keep p.1.1 (some f))).1] at r
        have m := pure_receipts w p
        rcases t with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] at r <;> omega

theorem five (h : Double L) (w : Five L) (s : Island L K a i) :
    5*subtotal K (emptyAt L) ≤ 5*Grow.peaks L K + subtotal K (spare L) := by
  have q (x) : 5*(K x * emptyAt L x) ≤
      5*sumI (fun j => Grow.peg L K j x) + K x * spare L x := by
    by_cases n : K x = 0
    · simp [n]
    by_cases z : count L x = 0
    · obtain ⟨j,g⟩ := live_at h z
      rw [show K x=1 by have := s.binary x;omega,show emptyAt L x=1 from ite_eq_left z]
      by_cases e : 5 ≤ spare L x
      · omega
      have := no_four w z g
      obtain ⟨p,b⟩ := pure_of_small z g (by omega)
      have a : Grow.peg L K j x = 1 := ite_eq_left ⟨n,p,by omega⟩
      have q := sumI_ge (fun u => Grow.peg L K u x) j
      rw [a] at q;omega
    simp [emptyAt,z]
  have v := census_mono 1 1 q
  rw [census_add,census_mul,census_mul,census_sumI 1 1 (Grow.peg L K)] at v
  exact v

theorem sharper (h : Double L) (w : Five L) (s : Island L K a i) :
    1302*census 1 1 K + 576*subtotal K (single L) ≤
      1431*subtotal K (count L) + 480*subtotal K (lateHole L) := by
  rcases alternatives h w s with r|⟨m,ss,b,e,z,v,n⟩
  · exact r
  have := Grow.area h w s m b
  have := five h w s
  have p : subtotal K (emptyAt L) + subtotal K (occupied L) = census 1 1 K := by
    unfold subtotal
    rw [←census_add]
    apply congrArg (census 1 1)
    funext x
    unfold occupied emptyAt;split <;>simp
  omega

theorem ratio (h : Double L) (w : Five L) : 434*2^d < 477*L.length := by
  have p := sum_rate h w (A:=1302) (C:=1431) 576 480 (by decide) (by decide)
    (fun _ _ _ s => sharper h w s)
  have q : ∀ n, 434*2^d ≠ 477*n := by
    clear p
    suffices ∀ m k, 434*2^m ≠ 477*k from this d
    intro m;induction m with
    | zero => intro k;omega
    | succ m ih =>
      intro k;rw [Nat.pow_succ];intro e
      exact ih (k/2) (by omega)
  have := q L.length;omega

end Ternary.Active.Refine.Foot.Offset.HubTight
