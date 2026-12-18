import Ternary.Coarse
namespace Ternary.Support
private theorem any_fit {a b x y z : P3} (hf : flags3 a b x y z)
    (hx : row x) (hw : size3 x = 11) : anyFit a b = true := by
  rcases hx.2.2.2.2.1 hw with rfl|rfl|rfl <;>
    simp only [flags3,bound] at hf <;>
    simp only [anyFit,fits,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] <;> grind

set_option maxHeartbeats 1000000 in
private theorem all_fit {a b x y z : P3} (hf : flags3 a b x y z)
    (hx : row x) (hy : row y) (hw : size3 x = 11) (hv : size3 y = 11) :
    allFit a b = true := by
  rcases hx.2.2.2.2.1 hw with rfl|rfl|rfl <;>
    rcases hy.2.2.2.2.1 hv with rfl|rfl|rfl <;>
    clear hx hy hw hv <;>
    simp only [flags3,bound] at hf <;>
    simp only [allFit,occupied,fits,Bool.or_eq_true,Bool.and_eq_true,
      beq_iff_eq,decide_eq_true_eq] <;> grind

theorem quick_pass {a b : P3} (h : admissible a b) : quick a b = true := by
  obtain ⟨x,y,z,hx,hy,hz,hf,e,f⟩ := sorted_rows h
  have hw := flags_width hf
  have h1 := hx.2.1
  have h2 := hy.2.1
  have h3 := hz.2.1
  simp only [quick,Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by grind,?_⟩,?_⟩,?_⟩,?_⟩
  · have p := hx.2.2.2.1
    have q := hy.2.2.2.1
    have r := hz.2.2.2.1
    simp only [flags3,bound,c30,c31] at hf p q r ⊢
    grind
  · have p := hx.2.2.1
    have q := hy.2.2.1
    have r := hz.2.2.1
    simp only [flags3,bound,c30,c31,c32] at hf p q r ⊢
    grind
  · by_cases hn : 36 ≤ width a b
    · exact .inl hn
    exact .inr (any_fit hf hx (by grind))
  · by_cases hn : 35 ≤ width a b
    · exact .inl hn
    exact .inr (all_fit hf hx hy (by grind) (by grind))

theorem keep_pass {p : P4} (hp : loose p) : keep p = true := by
  obtain ⟨_,_,s,t,u,v,n,h0,h1,h2,_⟩ := hp
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨n,u⟩,s⟩,t⟩,v⟩,quick_pass h0⟩,quick_pass h1⟩,quick_pass h2⟩

end Ternary.Support
