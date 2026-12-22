import Ternary.EmberFields

/-! The pointed cost of a missing activation. Count zero bins
separately from excess copies that cannot be removed as masks. -/
namespace Ternary.Ember
open Lower Chart Cycle DawnMix EmberAxis
set_option maxHeartbeats 2000000
variable {d : Nat} {A S M : List (Box (d+3))}

private theorem rowBound {n w : Nat} (c g b s : Letter → Nat)
    (hw : w ≤ 4) (hc : tri c = n) (hc' : ∀ j, n ≤ c j + 4)
    (hg : ∀ j, g j + w = 3 + c j)
    (hb : tri b = 2*w) (ht : ∀ j, b j ≤ w)
    (hs : ∀ j, 2*b j + s j ≤ 6) (hp : ∀ j, s j ≤ 2*g j) :
    let z := tri (fun j => gap (g j))
    let a := tri (fun j => extraOrd (s j))
    z ≤ 3 ∧ z + a ≤ 6 ∧
    (n = 4 → z ≤ 2 ∧ z + a + w ≤ 6 + (if w=3 then 1 else 0)) ∧
    (n = 5 → 2 ≤ w → z+a ≤ 2 ∧ (w < 4 → z = 0)) := by
  let z := tri (fun j => gap (g j))
  let a := tri (fun j => extraOrd (s j))
  have t (j) : gap (g j) + extraOrd (s j) ≤ 2 ∧
      3*extraOrd (s j) + 2*b j ≤ 6 ∧
      (w ≤ 2 → extraOrd (s j) + b j ≤ 2) := by
    have := hs j;have := hp j;have := ht j
    unfold gap extraOrd;omega
  have k : z+a ≤ 6 ∧ 3*a + 4*w ≤ 18 ∧ (w ≤ 2 → a+2*w ≤ 6) := by
    have := t 0;have := t 1;have := t 2
    simp only [z,a,tri] at hb ⊢;omega
  have l : z ≤ 3 ∧ (4 ≤ n → z ≤ 2) ∧ (w ≤ 2 → z = 0) ∧
      (5 ≤ n → w < 4 → z = 0) := by
    have := hg 0;have := hg 1;have := hg 2
    have := hc' 0;have := hc' 1;have := hc' 2
    simp only [tri,z,gap] at hc ⊢
    omega
  change z ≤ 3 ∧ z + a ≤ 6 ∧ _ ∧ _
  refine ⟨l.1,k.1,fun h => ⟨l.2.1 (by omega),?_⟩,fun h u => ?_⟩
  · change z+a+w ≤ _
    split <;> omega
  · change z+a ≤ 2 ∧ (w < 4 → z=0)
    omega

private theorem triLe {f : Letter → Nat} (i : Letter) : f i ≤ tri f := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by revert i;decide) with rfl|rfl|rfl <;> unfold tri <;> omega

private theorem combine {n : Nat} (w z a : Letter → Nat)
    (m : tri w = 2*n) (hn : n ≤ 5) (hw : ∀ i, w i ≤ 4)
    (t : ∀ i, z i ≤ 3 ∧ z i + a i ≤ 6 ∧
      (n = 4 → z i ≤ 2 ∧ z i + a i + w i ≤ 6 + (if w i=3 then 1 else 0)) ∧
      (n = 5 → 2 ≤ w i → z i+a i ≤ 2 ∧ (w i < 4 → z i = 0))) :
    tri z ≤ 4*(6-n) ∧ tri z + tri a ≤ 6*(6-n) := by
  have h := t 0;have j := t 1;have k := t 2
  have := hw 0;have := hw 1;have := hw 2
  unfold tri at m ⊢
  rcases (show n ≤ 3 ∨ n = 4 ∨ n = 5 by omega) with e|e|e
  · omega
  · have p := h.2.2.1 e;have q := j.2.2.1 e;have r := k.2.2.1 e
    clear h j k
    split at p <;> split at q <;> split at r <;> omega
  · have p := h.2.2.2 e (by omega);have q := j.2.2.2 e (by omega);have r := k.2.2.2 e (by omega)
    omega

theorem localFees (h : Mixed (A++S) M) (p : Pairs A) (x : Point d) :
    zeros A x ≤ 4*loss A x ∧ zeros A x + burden S x ≤ 6*loss A x := by
  obtain ⟨f,u,v,n⟩ := margins h p x
  obtain ⟨r,c,_,b⟩ := totals p x
  change _ = active A x at r c
  by_cases e : active A x = 6
  · have flat (l : Letter → Nat) (k : tri l = active A x) (y : ∀ i, active A x ≤ l i+4)
        (i : Letter) : l i = 2 := by
      have := y 0;have := y 1;have := y 2;unfold tri at k
      rcases (show i=0 ∨ i=1 ∨ i=2 by revert i;decide) with rfl|rfl|rfl <;> omega
    have q (i j) : gap (half A x i j) = 0 ∧ extraOrd (ordinary S x i j) = 0 := by
      have := flat _ r u i;have := flat _ c v j;have := cell h p x i j
      unfold gap extraOrd;omega
    have m := fun (i j) => (q i j).1
    have z := fun (i j) => (q i j).2
    simp [zeros,burden,grid,tri,m,z]
  let w := fun i => active A x - row A i x
  have we (i) : w i + row A i x = active A x :=
    Nat.sub_add_cancel (by rw [←r];exact triLe (f:=fun a => row A a x) i)
  have wk (i) : w i ≤ 4 := by have := u i;unfold w;omega
  have m : tri w = 2*active A x := by
    have := we 0;have := we 1;have := we 2
    simp only [tri] at r ⊢;omega
  refine combine w (fun i => tri fun j => gap (half A x i j))
    (fun i => tri fun j => extraOrd (ordinary S x i j)) m (by omega) wk (fun i => ?_)
  have g := we i
  apply rowBound (fun j => col A j x) (half A x i) (cross A x i) (ordinary S x i)
    (wk i) c v
  · intro j;have := (cell h p x i j).1;omega
  · have := f i;omega
  · intro j
    have y : tally (bins A tag i j) x ≤ col A j x := by
      rw [← b j];exact triLe (f:=fun i => tally (bins A tag i j) x) i
    have := (cell h p x i j).2.1;omega
  · intro j;have := (cell h p x i j).2.2.1;omega
  · intro j;have := (cell h p x i j).2.2.2;omega

end Ternary.Ember
