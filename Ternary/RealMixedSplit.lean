import Ternary.PartnerClosure
import Ternary.RealMixedCounts

/-! No single productive island can contain the whole support with
the stipulated projected counts. This uses no suffix budget. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Lower Chart SupportCode
attribute [local instance] eachCut

private theorem fixed1 : ∀ a b c : Cut,
    allAt 1 fast (a,none,b,c,some 2,()) ≠ 6 ∧
    allAt 1 fast (a,none,b,c,none,()) ≠ 6 := by decide +kernel

private theorem fixed4 : ∀ a b c : Cut,
    allAt 4 fast (a,some 2,b,c,none,()) ≠ 6 := by decide +kernel

theorem pocket_closed {v : Cut} (ok : v = some 2 ∨ v = none)
    (x : Window 5) (j : Fin 5) (u : Cut)
    (p : pocket v x = true) (e : allAt j (count B) x = 6) : pocket v (put x j u) = true := by
  have eq : axis x 1 = some 2 ∧ axis x 4 = v := by simpa [pocket] using p
  have one : j ≠ 1 := by
    rintro rfl
    have t : allAt 1 fast (put x 1 none) = 6 := by
      rw [count_eq] at e
      simpa only [allAt,sum4,sum3,put_twice] using e
    rcases x with ⟨a,b,c,d,k,⟨⟩⟩
    have hk : k = v := eq.2
    subst k
    rcases ok with rfl|rfl
    · exact (fixed1 a c d).1 t
    exact (fixed1 a c d).2 t
  have four : j ≠ 4 := by
    rintro rfl
    have t : allAt 4 fast (put x 4 none) = 6 := by
      rw [count_eq] at e
      simpa only [allAt,sum4,sum3,put_twice] using e
    rcases x with ⟨a,b,c,d,k,⟨⟩⟩
    have hb : b = some 2 := eq.1
    subst b
    exact fixed4 a c d t
  simp only [pocket,axis_put_other _ _ _ _ one,axis_put_other _ _ _ _ four]
  exact p

theorem main_closed (x : Window 5) (j : Fin 5) (u : Cut)
    (e : allAt j (count B) x = 6) : mainPart (put x j u) = mainPart x := by
  have eq (v : Cut) (ok : v = some 2 ∨ v = none) :
      pocket v (put x j u) = pocket v x := by
    have forward := pocket_closed ok x j u
    have e' : allAt j (count B) (put x j u) = 6 := by
      simpa only [allAt,sum4,sum3,put_twice] using e
    have backward (f : pocket v (put x j u) = true) : pocket v x = true := by
      simpa only [put_twice,put_back] using
        pocket_closed ok (put x j u) j (axis x j) f e'
    cases a : pocket v x with
    | true => exact forward a e
    | false =>
      cases b : pocket v (put x j u) with
      | false => rfl
      | true => exact (a.symm.trans (backward b)).symm
  unfold mainPart
  rw [eq _ (.inl rfl),eq _ (.inr rfl)]

variable {d : Nat} {L : List (Box d)} {K : Window d → Nat} {a : Window d} {i : Fin d}

theorem separated (h : Double L) (S : Island L K a i) (cap : sumI (component L i) = 5)
    (q : Section (component L i) a 5) (A : Agrees (fun x => count L (q.lift x)))
    (D : Residual (fun x => count L (q.lift x)))
    (Psub : ∀ x, mask P x = 1 → K (q.lift x) = 1) : False := by
  let F := fun x => mask U x = 1 ∧ pocket (some 2) x = true
  have cl (x j u) (e : F x) (t : allAt j (count B) x = 6) : F (put x j u) :=
    ⟨((wholeLine x j).mpr t).1 u,pocket_closed (.inl rfl) x j u e.2 t⟩
  have inv := walk_invariant_on h S cap q A D F (fun _ v => v.1) cl
  let x : Window 5 := (some 0,some 2,some 0,some 0,some 2,())
  let y : Window 5 := (some 0,some 0,some 0,some 0,some 1,())
  have p : mask P x = 1 := by decide +revert
  have t : mask P y = 1 := by decide +revert
  have f : F x := by unfold F; decide +revert
  have start := (inv _ (S.connected _ (by rw [Psub x p]; decide))).mp ⟨x,f,rfl⟩
  obtain ⟨w,e,we⟩ := (inv _ (S.connected _ (by rw [Psub y t]; decide))).mpr start
  obtain ⟨k,_,m⟩ := lifts q cap 1
  have k2 : axis w 1 = some 2 := (by simpa [pocket] using e.2 : axis w 1 = some 2 ∧
    axis w 4 = some 2).1
  have conflict : (some (0 : Fin 3)) = some 2 := by
    change axis y 1 = some 2
    rw [←m.axisEq,←we,m.axisEq,k2]
  exact (by decide : (some (0 : Fin 3)) ≠ some 2) conflict

theorem noIsland (h : Double L) (S : Island L K a i) (cap : sumI (component L i) = 5)
    (q : Section (component L i) a 5)
    (T : Window d → Nat) (sub : ∀ x, T x ≤ K x)
    (hB : count (q.project T L) = count B)
    (preserves : ∀ x, mask P x = 1 → T (q.lift x) = 1) : False := by
  have fix : Fixed (component L i) a T := fun x n => S.fixed x
    (fun z => n (Nat.eq_zero_of_le_zero (Nat.le_trans (sub x) (Nat.le_of_eq z))))
  refine separated h S cap q ?_ ?_ ?_
  · intro x hx
    rw [←hB]
    exact (q.mass fix L x (preserves x hx)).symm
  · unfold Residual
    rw [←hB]
    exact extraD q fix L
  intro x hx
  have := sub (q.lift x)
  have := S.binary (q.lift x)
  have := preserves x hx
  omega

end Ternary.Active.Refine.Foot.Mixed
