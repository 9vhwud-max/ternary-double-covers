import Ternary.HubTightBound
namespace Ternary.Active.Refine.Foot.Offset.HubTight
open Chart Lower Corner Cascade Toll Toll.Contact RG Front
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}


theorem gold (p : pure L i x) : Gold L i x := by
  obtain ⟨a,b,c,f,nd,_,hb,hc,hf,_,t⟩ := p.1.2.2.2.2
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
          simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,Option.some.injEq] at nd
          unfold Triple; grind
        refine ⟨⟨⟨none,?_⟩,?_⟩,none,by rw [e];exact p⟩
        · rw [e]; refine ⟨p.1.1,z,?_⟩
          simp only [allAt,reorder tr,e,OuterPay.send,OuterPay.ask,z,hb,hc,hf,vote,
            keep p.1.1,p.1.2.2.1,ite_true,ite_false,reduceCtorEq,OuterPay.surplusMark]
          rcases t with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> decide
        simp only [allAt,reorder tr,e,quoteAt,z,hb,hc,hf,ite_true,ite_false,reduceCtorEq]
        rcases t with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> decide

noncomputable def hot (L : List (Box d)) (x : Window d) :=
  if Hub L x then 1 else 0

theorem crossing (h : Double L) (w : Five L) (s : Island L K a i) :
    4*subtotal K (emptyAt L) ≤ 8*subtotal K (hot L) + 5*subtotal K (spare L) := by
  have row (x : Window d) : 4*V L K x ≤ W L K x + F L K x + 4*(K x * hot L x) := by
    by_cases v : V L K x = 0
    · rw [v]; omega
    have g (j) : Contact.edge L K j x ≤ if Gold L j x then 1 else 0 := by
      by_cases p : Contact.edge L K j x=0
      · rw [p]; exact Nat.zero_le _
      obtain ⟨_,_,t,_,_,m⟩ := top_edge s p
      rw [m,ite_eq_left ((gold_fixed L j x none).mp (gold t.1))]; decide
    have y := sumI_mono g
    change V L K x ≤ Front.rich L x at y
    have := Front.subset L x; have := limited L x
    have r := Contact.total s x
    obtain ⟨n,z,c⟩ := band w s v
    simp [n,z,occupied] at r
    rcases c with c|c
    · simp [W,Contact.price,c];omega
    have hub : 3 ≤ V L K x → Hub L x := fun a => ⟨z,by omega,by omega,.inl ⟨c,by omega⟩⟩
    by_cases eu : 3 ≤ V L K x
    · simp [W,Contact.price,c,hot,n,hub eu];omega
    simp [W,Contact.price,c,n];omega
  have u := census_mono 1 1 row
  rw [census_mul,census_add,census_add,census_mul,(Contact.tally w).1,(Contact.tally w).2] at u
  have := defect h w s
  unfold subtotal at *; omega

end Ternary.Active.Refine.Foot.Offset.HubTight
