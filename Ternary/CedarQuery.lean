import Ternary.CedarIndex

/-! The numerical index is only a speedup: every member of the near-optimal catalogue below the cap is returned. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

private theorem follow {s t i : Nat} (e : (s &&& t) = s) (h : s.testBit i = true) :
    t.testBit i = true := by
  have v := congrArg (fun u => Nat.testBit u i) e
  simpa only [Nat.testBit_and,h,Bool.true_and] using v

private theorem thresh_mono {i a b : Nat} (j : Fin 16) (h : a ≤ b)
    (u : (thresh j a).testBit i = true) : (thresh j b).testBit i = true := by
  have test : ∀ j : Fin 16, ∀ n : Fin 9, lane j n &&& lane j (n.val+1) = lane j n := by
    decide +kernel
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction b with
  | zero => exact u
  | succ n ih =>
    let k := a+n
    change (thresh j k).testBit i = true at ih
    change (thresh j (k+1)).testBit i = true
    by_cases v : 9 ≤ k
    · rw [show thresh j (k+1) = thresh j k by unfold thresh; congr 1; omega]
      exact ih
    unfold thresh at ih ⊢
    rw [Nat.min_eq_left (by omega : k ≤ 9)] at ih
    rw [Nat.min_eq_left (by omega : k+1 ≤ 9)]
    exact follow (test j ⟨k,by omega⟩) ih

theorem mask_mono {x y : P4} (e : fits4 x y = true) {j : Nat}
    (h : (mask x).testBit j = true) : (mask y).testBit j = true := by
  simp only [mask,Nat.testBit_and,Bool.and_eq_true] at h ⊢
  simp only [fits4,Xylem.fits,Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨e0,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,e7⟩,
    ⟨⟨⟨⟨⟨⟨e8,e9⟩,e10⟩,e11⟩,e12⟩,e13⟩,e14⟩,e15⟩ := e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨thresh_mono 0 (of_decide_eq_true e1) h0,
    thresh_mono 1 (of_decide_eq_true e2) h1⟩,
    thresh_mono 2 (of_decide_eq_true e3) h2⟩,
    thresh_mono 3 (of_decide_eq_true e5) h3⟩,
    thresh_mono 4 (of_decide_eq_true e4) h4⟩,
    thresh_mono 5 (of_decide_eq_true e6) h5⟩,
    thresh_mono 6 (of_decide_eq_true e7) h6⟩,
    thresh_mono 7 (of_decide_eq_true e0) h7⟩,
    thresh_mono 8 (of_decide_eq_true e9) h8⟩,
    thresh_mono 9 (of_decide_eq_true e10) h9⟩,
    thresh_mono 10 (of_decide_eq_true e11) h10⟩,
    thresh_mono 11 (of_decide_eq_true e13) h11⟩,
    thresh_mono 12 (of_decide_eq_true e12) h12⟩,
    thresh_mono 13 (of_decide_eq_true e14) h13⟩,
    thresh_mono 14 (of_decide_eq_true e15) h14⟩,
    thresh_mono 15 (of_decide_eq_true e8) h15⟩

private theorem enlisted (n o w : Nat) {k : Nat} (hk : k < 2^n)
    (h : w.testBit k = true) : cardAt (o+k) ∈ enlist n o w := by
  have nw : w ≠ 0 := by intro t; simp [t] at h
  induction n generalizing o w k with
  | zero => rw [show k=0 by omega]; simp [enlist,nw]
  | succ n ih =>
    rw [Nat.pow_succ] at hk
    simp only [enlist,nw,ite_false,List.mem_append]
    by_cases v : k < 2^n
    · exact .inl (ih _ _ v (by rw [Nat.testBit_mod_two_pow]; simp [v,h]) (by
        intro y
        have z : (w % 2^2^n).testBit k = true := by rw [Nat.testBit_mod_two_pow]; simp [v,h]
        simp [y] at z))
    · have g : (w / 2^2^n).testBit (k-2^n) = true := by
        rw [Nat.testBit_div_two_pow,show k-2^n+2^n=k by omega,h]
      rw [show o+k=o+2^n+(k-2^n) by omega]
      exact .inr (ih _ _ (by omega) g (by intro e; simp [e] at g))

set_option maxHeartbeats 28000000 in
theorem indexed : Aster.tables.all (fun x =>
    let m := mask x
    let j := m.log2
    decide (j < 512) && m.testBit j && (cardAt j == pack x)) = true := by
  decide +kernel

theorem contains {x v : P4} (h : x ∈ Aster.tables) (e : fits4 x v = true) :
    pack x ∈ shortlist v := by
  have t := List.all_eq_true.mp indexed x h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at t
  rw [← t.2]
  have a := enlisted 9 0 _ t.1.1 (mask_mono e t.1.2)
  rwa [Nat.zero_add] at a

theorem quick_ok {a b : P4} (u : Present a b)
    (t : mass4 (massRow a b) ≤ 67) :
    quick (massRow a b) (add4 a b) (mass4 (massRow a b) == 66) = true := by
  obtain ⟨x,p,y,q,z,w⟩ := u.small t
  have cap : mass4 (add4 a b) < 128 := by
    rw [massRow,plus_size,plus_size] at t
    rw [plus_size]
    omega
  refine List.any_eq_true.mpr ⟨pack x,contains p w.px,List.any_eq_true.mpr
    ⟨pack y,contains q w.py,?_⟩⟩
  have cont : mass4 (massRow a b) = 66 → (shortlist (add4 a b)).contains (pack z) = true := by
    intro m
    have := w.p.floor
    have := w.q.floor
    have := w.r.floor
    have := w.weight
    exact List.contains_iff_mem.mpr (contains (w.r.near (by omega)) w.pz)
  have le : fits4 (add4 x y) (massRow a b) = true := by rw [w.total,fits4_plus]
  have eq : pack (massRow a b) - pack (add4 x y) = pack z := by
    rw [w.total,pack_plus]; omega
  rw [← pack_plus,sub_ok le (by omega),eq,sub_ok w.pz cap]
  by_cases m : mass4 (massRow a b) = 66
  · rw [cont m]; simp
  simp [m]

end Ternary.Cedar
